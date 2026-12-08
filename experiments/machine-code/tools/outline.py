"""outline.py <program> <symbol>: the loops of a function in an image.

`symbol` is the name of the function, or a part of it that no other has.

For every loop: where it begins, from where it goes round, where it leaves
to, which registers its instructions write, which stores and calls it has,
and which loops lie inside it. That is what the statement of a loop in a
proof has to say: the state that the loop leaves differs from the state it
met in these registers and in this memory.

Read from the disassembly alone; nothing here is trusted by a proof.
"""
import re
import subprocess
import sys

REG = ("zero ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 "
       "s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6").split()
BRANCH = {"beq", "bne", "blt", "bge", "bltu", "bgeu", "beqz", "bnez"}
STORE = {"sw", "sh", "sb", "swsp"}


def function(program, symbol):
    """The instructions of the one function whose name contains `symbol`."""
    text = subprocess.run(["riscv64-elf-objdump", "-d", "-M", "no-aliases,numeric=no", program],
                          capture_output=True, text=True, check=True).stdout
    found, name, code = [], None, []
    for line in text.splitlines():
        head = re.match(r"([0-9a-f]+) <(.+)>:", line)
        if head:
            name, code = head.group(2), []
            if symbol in name:
                found.append((name, code))
            continue
        m = re.match(r"\s*([0-9a-f]+):\s+[0-9a-f]+\s+(\S+)\s*(.*)", line)
        if m and name:
            code.append((int(m.group(1), 16), m.group(2).replace("c.", ""), m.group(3).strip()))
    exact = [f for f in found if f[0] == symbol]
    if len(exact) != 1 and len(found) != 1:
        sys.exit(f"{len(found)} functions have `{symbol}` in their name")
    return (exact or found)[0]


def target(args):
    """The address that a branch or a jump names."""
    m = re.search(r"([0-9a-f]+) <", args)
    return int(m.group(1), 16) if m else None


def flow(code):
    """Where each instruction can go on to, inside the function."""
    inside = {a for a, _, _ in code}
    after = {a: b for (a, _, _), (b, _, _) in zip(code, code[1:])}
    succ = {}
    for a, op, args in code:
        rd = args.split(",")[0]
        if op in BRANCH:
            nexts = [after.get(a), target(args)]
        elif op == "j" or (op == "jal" and rd == "zero"):
            nexts = [target(args)]
        elif op == "jr" or (op == "jalr" and rd == "zero"):
            nexts = []
        else:
            nexts = [after.get(a)]
        succ[a] = [n for n in nexts if n in inside]
    return succ


def dominators(entry, succ):
    """For every instruction, the instructions that every way to it passes."""
    pred = {a: [] for a in succ}
    for a, nexts in succ.items():
        for n in nexts:
            pred[n].append(a)
    order = sorted(succ)
    dom = {a: set(order) for a in order}
    dom[entry] = {entry}
    changed = True
    while changed:
        changed = False
        for a in order:
            if a == entry or not pred[a]:
                continue
            new = set.intersection(*(dom[p] for p in pred[a])) | {a}
            if new != dom[a]:
                dom[a], changed = new, True
    return dom, pred


def loops(entry, succ):
    """The loops, by where they begin: their instructions and their way round."""
    dom, pred = dominators(entry, succ)
    found = {}
    for a, nexts in succ.items():
        for head in nexts:
            if head in dom[a]:
                body, todo = {head, a}, [a]
                while todo:
                    for p in pred[todo.pop()]:
                        if p not in body:
                            body.add(p)
                            todo.append(p)
                loop = found.setdefault(head, {"body": set(), "round": []})
                loop["body"] |= body
                loop["round"].append(a)
    return found


def written(op, args):
    """The register that an instruction writes, if it writes one."""
    if op in BRANCH or op in STORE or op in ("j", "jr", "nop", "ecall", "ebreak", "mret", "wfi"):
        return None
    if op in ("jal", "jalr") and "," not in args.split("(")[0]:
        return "ra"
    rd = args.split(",")[0]
    return rd if rd in REG and rd != "zero" else None


def main():
    name, code = function(sys.argv[1], sys.argv[2])
    entry = code[0][0]
    succ = flow(code)
    found = loops(entry, succ)
    at = {a: (op, args) for a, op, args in code}
    print(f"{name} at 0x{entry:x}: {len(code)} instructions, {len(found)} loops")
    for head in sorted(found):
        body = found[head]["body"]
        leaves = sorted({n for a in body for n in succ[a] if n not in body})
        ends = sorted(a for a in body if not succ[a])
        regs = sorted({REG.index(r) for a in body if (r := written(*at[a]))})
        stores = [f"{at[a][0]} {at[a][1]}" for a in sorted(body) if at[a][0] in STORE]
        calls = [f"0x{a:x}: {at[a][1]}" for a in sorted(body)
                 if at[a][0] in ("jal", "jalr") and written(*at[a]) == "ra"]
        within = [h for h in sorted(found) if h != head and found[h]["body"] < body]
        print(f"\nloop at 0x{head:x}, {len(body)} instructions")
        print("  goes round from: " + ", ".join(f"0x{a:x}" for a in sorted(found[head]["round"])))
        print("  leaves to: " + (", ".join(f"0x{a:x}" for a in leaves) or "nowhere"))
        if ends:
            print("  returns or jumps away at: " + ", ".join(f"0x{a:x}" for a in ends))
        print("  writes: " + ", ".join(f"{REG[r]} (x{r})" for r in regs))
        print("  stores: " + ("; ".join(stores) or "none"))
        print("  calls: " + ("; ".join(calls) or "none"))
        if within:
            print("  inside it: " + ", ".join(f"the loop at 0x{h:x}" for h in within))
        if len(leaves) == 1 and not stores and not calls and not ends:
            state = "t"
            for r in regs:
                state = f"({state}.set {r}#5 j{r})"
            names = " ".join(f"j{r}" for r in regs)
            print(f"  leaves: ∃ {names}, u = {state}.jump 0x{leaves[0]:x}#32")


if __name__ == "__main__":
    main()
