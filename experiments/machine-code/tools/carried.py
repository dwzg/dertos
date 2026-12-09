#!/usr/bin/env python3
"""What a loop of the machine carries from one round to the next, seen in
a run, and whether that is enough to place the variables that the debug
information does not place.

    carried.py <program> <symbol> <hints.json> <images> <system> [report.md]

`hints.json` is what `hints.py` writes beside its table. `<images>` is the
folder of the prepared images of a board (`target/images/riscv32-virt`),
`<system>` the name of the system that `<program>` is the kernel of. The
system runs twice in the emulator, which counts instructions and so does
the same both times: once for the order of the instructions of the
function, once for the registers at the first instruction of every loop.

Nothing here is believed. A register is carried if it is written in the
loop and its value at the first instruction can still be read (liveness,
from the instructions alone). In the run a carried register *counts* if
it moves by the same amount in every round; otherwise it is a *result*,
unless it never changed in the run, which says nothing.
A counter of the source that the debug information lost is placed if
some register counts; lost results are placed if the loop carries as
many results as are lost. Each is a candidate for a proof to check.
"""

import json
import pathlib
import re
import subprocess
import sys
import tempfile

sys.path.insert(0, str(pathlib.Path(__file__).parent))
import outline

# Where the first stage of the emulated RISC-V board looks for the signed
# list of a system (`boards/qemu/layout.rs`).
LIST = 0x80003000
ARGUMENTS = [f"a{n}" for n in range(8)]
SCRATCH = ["ra"] + [f"t{n}" for n in range(7)] + ARGUMENTS
KEPT = ["sp", "ra", "a0", "a1"] + [f"s{n}" for n in range(12)]
LOST = ("nowhere", "in part")
TWO = ("add", "and", "or", "xor", "sub", "addi", "andi", "slli", "srli", "srai")


def call(op, args):
    return op in ("jal", "jalr") and outline.written(op, args) == "ra"


def use(op, args):
    """The registers that an instruction reads and those it writes."""
    if call(op, args):
        return set(ARGUMENTS), set(SCRATCH)
    names = [n for n in re.findall(r"[a-z][a-z0-9]+", re.sub(r"<.*?>|0x[0-9a-f]+", "", args)) if n in outline.REG and n != "zero"]
    rd = outline.written(op, args)
    if op in ("jr", "jalr", "ret"):
        return set(names) | set(KEPT), set()
    # The short forms name the register that they read and write once.
    both = rd and len(args.split(",")) == 2 and op in TWO
    return set(names if both or not rd else names[1:]), ({rd} if rd else set())


def live(code, succ):
    """For every instruction, the registers whose value can still be read."""
    uses = {a: use(op, args) for a, op, args in code}
    before = {a: set() for a in uses}
    changed = True
    while changed:
        changed = False
        for a, _, _ in reversed(code):
            reads, writes = uses[a]
            after = set().union(*(before[n] for n in succ[a])) if succ[a] else set()
            new = reads | (after - writes)
            if new != before[a]:
                before[a], changed = new, True
    return before, uses


def emulator(images, system, *more):
    images = pathlib.Path(images)
    loaded = [f"loader,file={images / system}"]
    tasks = [task for task in sorted(images.glob(f"{system}-*")) if not task.suffix]
    # A name that goes on from the name of a task is a tampered copy of it.
    loaded += [f"loader,file={task}" for task in tasks if not any(task.name.startswith(other.name + "-") for other in tasks)]
    loaded += [f"loader,file={images / system}.list,addr={LIST:#x},force-raw=on"]
    command = ["qemu-system-riscv32", "-machine", "virt", "-bios", "none", "-icount", "shift=0,sleep=off",
               "-display", "none", "-monitor", "none", "-serial", "stdio",
               "-semihosting-config", "enable=on,target=native", "-kernel", str(images / "first"),
               "-accel", "tcg,one-insn-per-tb=on"]
    for device in loaded:
        command += ["-device", device]
    subprocess.run(command + list(more), stdin=subprocess.DEVNULL, capture_output=True, check=True, timeout=600)


def main():
    program, symbol, hints, images, system = sys.argv[1:6]
    function, code = outline.function(program, symbol)
    succ = outline.flow(code)
    loops = outline.loops(code[0][0], succ)
    before, uses = live(code, succ)
    first, last = code[0][0], code[-1][0]
    rows = {row["head"]: row for row in json.loads(pathlib.Path(hints).read_text())}

    with tempfile.TemporaryDirectory() as scratch:
        order, state = pathlib.Path(scratch) / "order", pathlib.Path(scratch) / "state"
        emulator(images, system, "-d", "exec,nochain", "-dfilter", f"{first:#x}..{last:#x}", "-D", str(order))
        heads = ",".join(f"{head:#x}+2" for head in sorted(loops))
        emulator(images, system, "-d", "cpu,nochain", "-dfilter", heads, "-D", str(state))
        # `Trace 0: 0x... [.../<address>/.../...]`
        ran = [int(m.group(1), 16) for m in re.finditer(r"^Trace.*?\[[^/]*/([0-9a-f]+)/", order.read_text(), re.M)]
        seen = []
        for block in state.read_text().split(" priv ")[1:]:
            pc = int(re.search(r"^ pc\s+([0-9a-f]+)", block, re.M).group(1), 16)
            seen.append((pc, {name: int(value, 16) for name, value in re.findall(r"x\d+/(\w+)\s+([0-9a-f]{8})", block)}))

    # The times a loop is entered, each with the registers at its rounds.
    # A round belongs to the entry before it if nothing outside the loop
    # ran in between (what a called function runs is not in the list).
    assert [pc for pc, _ in seen] == [a for a in ran if a in loops], "the two runs differ"
    entries, open_, states = {head: [] for head in loops}, {}, iter(seen)
    for address in ran:
        for head in list(open_):
            if address not in loops[head]["body"]:
                del open_[head]
        if address in loops:
            _, registers = next(states)
            if address not in open_:
                open_[address] = []
                entries[address].append(open_[address])
            open_[address].append(registers)

    out = [f"# What the loops of `{function}` carry, in a run of `{system}`", "",
           "| Loop at | In | Entered | Rounds at most | Carried | Count (by) | Results | Do not change in the run | Counters lost | Results lost | Ways to place them | Verdict |",
           "|---|---|---|---|---|---|---|---|---|---|---|---|"]
    verdicts, ways, short, agree = {}, [], 0, [0, 0]
    for head in sorted(loops):
        body = loops[head]["body"]
        row = rows[head]
        carried = sorted(r for r in before[head] if any(r in uses[a][1] for a in body))
        times = entries[head]
        longest = max(map(len, times), default=0)
        counts, results, still = {}, [], []
        for r in carried:
            steps = {(b[r] - a[r]) % 2**32 for t in times for a, b in zip(t, t[1:])}
            if not steps or steps == {0}:
                still.append(r)
            elif len(steps) == 1:
                step = steps.pop()
                counts[r] = step - 2**32 if step >= 2**31 else step
            else:
                results.append(r)
        variables = row.get("variables") or {}
        lost = {what: [v for v, (form, _, _, role) in variables.items() if form in LOST and role == what] for what in ("counter", "result")}
        # Without a run: every way to give each lost variable a carried
        # register of its own.
        wanted, way = len(lost["counter"]) + len(lost["result"]), 1
        for n in range(wanted):
            way *= max(len(carried) - n, 0)
        if row["kind"] == "core" and wanted:
            ways.append(way)
            short += way == 0
        # What the instructions say counts, against what the run says.
        for r in row.get("steps") or []:
            if r in counts or r in results:
                agree[r in counts] += 1
        if row["kind"] not in ("core", "shell"):
            verdict = ""
        elif not lost["counter"] and not lost["result"]:
            verdict = "nothing to place"
        elif longest < 2:
            verdict = "not run twice round"
        else:
            counter = not lost["counter"] or bool(counts)
            wanted = len(lost["result"])
            verdict = ("no register counts" if not counter else
                       "placed" if wanted == len(results) else
                       "more results carried than lost" if wanted < len(results) else
                       "a result did not change in the run" if wanted <= len(results) + len(still) else
                       "fewer results carried than lost")
        verdicts.setdefault(row["kind"], []).append(verdict)
        out.append(f'| {head:#x} | {row["kind"]} | {len(times)} | {longest} | {", ".join(carried)} | '
                   f'{", ".join(f"{r} ({c:+})" for r, c in counts.items())} | {", ".join(results)} | {", ".join(still)} | '
                   f'{", ".join(lost["counter"])} | {", ".join(lost["result"])} | {way if wanted else ""} | {verdict} |')
    out.append("")
    for kind in ("core", "shell"):
        found = verdicts.get(kind, [])
        out.append(f"In the {kind}, {len(found)} loops: " + ", ".join(f"{v} {found.count(v)}" for v in sorted(set(found))) + ".")
    some = [w for w in ways if w]
    out.append(f"Loops of the core with a counter or a result to place: {len(ways)}. In {short} the loop carries fewer registers than that. "
               f"In the others there are {min(some, default=0)} to {max(some, default=0)} ways to give each a carried register of its own, {sum(some)} in all.")
    out.append(f"Registers that one instruction of a loop moves by a constant, and that the run decides: {sum(agree)}, of them counting in the run: {agree[1]}.")
    text = "\n".join(out) + "\n"
    if len(sys.argv) > 6:
        pathlib.Path(sys.argv[6]).write_text(text)
    print(text)


if __name__ == "__main__":
    main()
