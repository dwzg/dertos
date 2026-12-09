#!/usr/bin/env python3
"""What the compiler's debug information says at the loops of a function.

For every loop that `outline.py` finds in the machine code of a function,
this asks the debug information of the program three things, and counts the
answers:

1. Which loop of the source is it? The line table gives every instruction
   its place in the source, through every function that was inlined. The
   loop of the source is the innermost one that contains the places of
   (nearly) all instructions of the machine's loop.
2. Is it the only loop of the machine for that loop of the source, in that
   inlined copy?
3. Where is every variable that the loop of the source names, at the first
   instruction of the machine's loop? In a register, in memory, in pieces,
   a constant, a computed value, or nowhere.

Nothing here is believed: this is a count of how much a proof about the
bytes could be told, each claim to be checked by the proof.

usage: hints.py <program> <symbol> [report.md]
needs: llvm-dwarfdump and llvm-symbolizer (LLVM, default Homebrew's), and
       what outline.py needs
"""
import json, os, pathlib, re, subprocess, sys

import outline

LLVM = os.environ.get("LLVM", "/opt/homebrew/opt/llvm/bin")
ROOT = pathlib.Path(__file__).resolve().parents[3]
# The share of a machine loop's instructions that a loop of the source must
# contain to be its loop: the compiler moves a few to places without a line.
MOST = 0.9


def run(tool, *args):
    return subprocess.run([f"{LLVM}/{tool}", *args], capture_output=True, text=True, check=True).stdout


# The debug information, as a tree.

class Die:
    def __init__(self, offset, depth, tag):
        self.offset, self.depth, self.tag = offset, depth, tag
        self.attrs, self.children, self.parent = {}, [], None

    def name(self):
        if "DW_AT_name" in self.attrs:
            return self.attrs["DW_AT_name"].strip('"')
        origin = self.attrs.get("DW_AT_abstract_origin", "")
        return m.group(1) if (m := re.search(r'"(.*)"', origin)) else None

    def origin(self):
        m = re.match(r"0x([0-9a-f]+)", self.attrs.get("DW_AT_abstract_origin", ""))
        return int(m.group(1), 16) if m else None

    def ranges(self):
        if "DW_AT_ranges" in self.attrs:
            found = re.findall(r"\[0x([0-9a-f]+), 0x([0-9a-f]+)\)", self.attrs["DW_AT_ranges"])
            return [(int(a, 16), int(b, 16)) for a, b in found]
        if "DW_AT_low_pc" in self.attrs and "DW_AT_high_pc" in self.attrs:
            return [(int(self.attrs["DW_AT_low_pc"], 16), int(self.attrs["DW_AT_high_pc"], 16))]
        return []

    def covers(self, address):
        return any(a <= address < b for a, b in self.ranges())


def dies(program):
    """Every entry of the debug information by its offset."""
    by_offset, stack, die, attr = {}, [], None, None
    for line in run("llvm-dwarfdump", "--debug-info", program).splitlines():
        if m := re.match(r"0x([0-9a-f]+):( +)(DW_TAG_\w+|NULL)", line):
            attr = None
            if m.group(3) == "NULL":
                die = None
                continue
            die = Die(int(m.group(1), 16), len(m.group(2)) // 2, m.group(3))
            while stack and stack[-1].depth >= die.depth:
                stack.pop()
            if stack:
                die.parent = stack[-1]
                stack[-1].children.append(die)
            stack.append(die)
            by_offset[die.offset] = die
        elif die and (m := re.match(r"\s+(DW_AT_\w+)\t\((.*)$", line)):
            attr = m.group(1)
            die.attrs[attr] = m.group(2).removesuffix(")")
        elif die and attr and line.strip():
            die.attrs[attr] += "\n" + line.strip()
        else:
            attr = None
    return by_offset


def chain(die, address):
    """The entries from `die` inward whose code contains `address`."""
    found = [die]
    while True:
        inner = [c for c in found[-1].children if c.tag in SCOPES and c.covers(address)]
        if not inner:
            return found
        found.append(inner[0])


SCOPES = ("DW_TAG_lexical_block", "DW_TAG_inlined_subroutine")
VARIABLES = ("DW_TAG_variable", "DW_TAG_formal_parameter")


def variables(die):
    """The variables of the copy of a function that `die` begins, without
    those of functions inlined into it."""
    for child in die.children:
        if child.tag in VARIABLES:
            yield child
        elif child.tag == "DW_TAG_lexical_block":
            yield from variables(child)


def where(variable, address):
    """In which form the debug information gives a variable at an address."""
    if "DW_AT_const_value" in variable.attrs:
        return "constant"
    location = variable.attrs.get("DW_AT_location")
    if location is None:
        return "nowhere"
    lines = location.split("\n")
    if len(lines) > 1 or re.match(r"0x[0-9a-f]+:", lines[0]):
        here = None
        for line in lines:
            if m := re.match(r"\[0x([0-9a-f]+), 0x([0-9a-f]+)\): (.*)", line):
                if int(m.group(1), 16) <= address < int(m.group(2), 16):
                    here = m.group(3)
        if here is None:
            return "nowhere"
    else:
        here = lines[0]
    ops = re.findall(r"DW_OP_(\w+)", here)
    pieces = [p.strip() for p in re.split(r",?\s*DW_OP_piece 0x[0-9a-f]+", here)] if "piece" in ops else [here]
    kinds = {kind(p) for p in pieces[: -1 if "piece" in ops else None]}
    if "nowhere" in kinds and len(kinds) > 1:
        return "in part"
    if len(kinds) > 1:
        return "pieces"
    return kinds.pop() if kinds else "nowhere"


def kind(expression):
    ops = re.findall(r"DW_OP_(\w+)", expression)
    if not ops:
        return "nowhere"
    if len(ops) == 1 and re.fullmatch(r"reg\d+", ops[0]):
        return "register"
    if "stack_value" in ops:
        return "computed" if any(re.match(r"b?reg|fbreg|deref", op) for op in ops) else "constant"
    return "memory"


# The loops of the source.

def blank(text):
    """The text with comments, strings and characters blanked, places kept."""
    def spaces(m):
        return re.sub(r"[^\n]", " ", m.group(0))
    text = re.sub(r"//[^\n]*|/\*.*?\*/", spaces, text, flags=re.S)
    text = re.sub(r'b?"(\\.|[^"\\])*"', spaces, text, flags=re.S)
    return re.sub(r"b?'(\\.|[^'\\])'", spaces, text)


def source_loops(path, cache={}):
    """The loops of a source file: (first line, last line, text)."""
    if path in cache:
        return cache[path]
    try:
        text = blank(pathlib.Path(path).read_text())
    except OSError:
        cache[path] = None
        return None
    found = []
    for m in re.finditer(r"\b(while|loop|for)\b", text):
        before = text[text.rfind("\n", 0, m.start()) + 1 : m.start()]
        if m.group(1) == "for" and (re.search(r"\bimpl\b", before) or text[m.end() : m.end() + 1] == "<"):
            continue
        depth, at = 0, m.end()
        while at < len(text) and not (text[at] == "{" and depth == 0):
            depth += text[at] in "(["
            depth -= text[at] in ")]"
            if text[at] == ";" and depth == 0:
                break
            at += 1
        if at >= len(text) or text[at] != "{":
            continue
        if m.group(1) == "for" and not re.search(r"\bin\b", text[m.end() : at]):
            continue
        depth, end = 0, at
        while end < len(text):
            depth += text[end] == "{"
            depth -= text[end] == "}"
            if depth == 0:
                break
            end += 1
        line = lambda position: text.count("\n", 0, position) + 1
        found.append((line(m.start()), line(end), text[m.start() : end + 1]))
    cache[path] = found
    return found


def role(name, text):
    """What a loop of the source does with a variable that exists before
    it: count with it, change it otherwise, or only read it."""
    if re.search(rf"\b{name}\s*[+-]=\s*\d", text):
        return "counter"
    if re.search(rf"\b{name}\s*([-+*/|&^]|<<|>>)?=[^=]", text):
        return "result"
    return "read only"


def local(path):
    """A source file's name without what is before the repository or the
    toolchain."""
    path = str(path)
    if path.startswith(str(ROOT)):
        return path[len(str(ROOT)) + 1 :]
    return re.sub(r"^.*/(library|registry/src/[^/]+)/", r"\1/", path)


def crate(path):
    """Which part of the system a source file belongs to."""
    path = local(path)
    if path.startswith("crates/dertos-core/"):
        return "core"
    if path.startswith(("crates/", "boards/")):
        return "shell"
    return "library"


def readable(path):
    """Where a file of the library is on this machine: the debug
    information names the place where the compiler was built."""
    if os.path.exists(path):
        return path
    if m := re.search(r"/(library/.*)$", path):
        sysroot = subprocess.run(["rustc", "--print", "sysroot"], capture_output=True, text=True).stdout.strip()
        return f"{sysroot}/lib/rustlib/src/rust/{m.group(1)}"
    return path


def main():
    program, symbol = sys.argv[1], sys.argv[2]
    function, code = outline.function(program, symbol)
    succ = outline.flow(code)
    at = {a: (op, args) for a, op, args in code}
    loops = outline.loops(code[0][0], succ)
    addresses = [a for a, _, _ in code]
    symbolized = run("llvm-symbolizer", f"--obj={program}", "--output-style=JSON", "--inlines", *map(hex, addresses))
    # The frames of an instruction, outermost first.
    frames = {}
    for entry in json.loads(symbolized):
        frames[int(entry["Address"], 16)] = list(reversed(entry["Symbol"]))
    by_offset = dies(program)
    top = next(d for d in by_offset.values() if d.tag == "DW_TAG_subprogram" and d.covers(code[0][0]))

    rows, per_source, lined, unlined = [], {}, 0, 0
    for head in sorted(loops):
        body = sorted(loops[head]["body"])
        # For every loop of the source that some instruction is in, as
        # (depth of the frame, file, first line, last line): how many
        # instructions are in it, and how many are elsewhere. An
        # instruction without a line (the compiler gives line 0 to code it
        # has merged or moved) is neither.
        counts, against = {}, {}
        for address in body:
            for depth, frame in enumerate(frames[address]):
                path = readable(frame["FileName"])
                for first, last, _ in source_loops(path) or []:
                    if first <= frame["Line"] <= last:
                        counts[depth, path, first, last] = counts.get((depth, path, first, last), 0) + 1
        for loop in counts:
            depth, path, first, last = loop
            for address in body:
                frame = frames[address][depth] if depth < len(frames[address]) else None
                if frame is None or readable(frame["FileName"]) != path or (frame["Line"] and not first <= frame["Line"] <= last):
                    against[loop] = against.get(loop, 0) + 1
        unlined += sum(1 for address in body if frames[address][-1]["Line"] == 0)
        lined += len(body)
        covering = [loop for loop in counts if against.get(loop, 0) <= (1 - MOST) * len(body)]
        # The innermost: the deepest frame, then the shortest loop.
        covering.sort(key=lambda l: (-l[0], l[3] - l[2]))
        row_lines = sum(1 for address in body if frames[address][-1]["Line"] == 0)
        row = {"head": head, "size": len(body), "inside": sum(1 for h in loops if h != head and loops[h]["body"] < loops[head]["body"])}
        head_frames = frames[head]
        row["line"] = f'{local(head_frames[-1]["FileName"])}:{head_frames[-1]["Line"]}'
        if not covering:
            row["kind"] = "no loop in the source"
            # Whose code it is: the innermost function of the repository
            # on the way to the first instruction.
            ours = [f for f in head_frames if crate(f["FileName"]) != "library"]
            row["of"] = crate(ours[-1]["FileName"]) if ours else "library"
            row["from"] = f'{local(ours[-1]["FileName"])}:{ours[-1]["Line"]}' if ours else "?"
            rows.append(row)
            continue
        depth, path, first, last = covering[0]
        text = next(t for f, l, t in source_loops(path) if (f, l) == (first, last))
        row["kind"] = crate(path)
        row["source"] = f"{local(path)}:{first}"
        row["function"] = head_frames[depth]["FunctionName"] if depth < len(head_frames) else "?"
        row["depth"] = depth
        # The copy of the function that has the loop: the inlined entry at
        # that depth on the way to the first instruction.
        way = chain(top, head)
        copies = [top] + [d for d in way if d.tag == "DW_TAG_inlined_subroutine"]
        key = (path, first, copies[depth].offset if depth < len(copies) else None)
        per_source.setdefault(key, []).append(head)
        row["key"] = key
        if depth >= len(copies):
            row["variables"] = None
            rows.append(row)
            continue
        copy = copies[depth]
        named = set(re.findall(r"[A-Za-z_]\w*", text))
        # The variables that the loop of the source names and that exist
        # before it: its parameters, and what is declared above it. These
        # are what a statement about the loop is about; a variable that is
        # declared inside it begins anew in every round.
        def before(variable):
            described = by_offset.get(variable.origin(), variable)
            line = int(described.attrs.get("DW_AT_decl_line", "0"))
            return described.tag == "DW_TAG_formal_parameter" or not first <= line <= last
        declared, concrete = {}, {}
        if (origin := copy.origin()) in by_offset:
            for variable in variables(by_offset[origin]):
                declared.setdefault(variable.name(), []).append(variable)
        for variable in variables(copy):
            concrete.setdefault(variable.name(), []).append(variable)
            declared.setdefault(variable.name(), []).append(variable)
        order = ["register", "memory", "pieces", "constant", "computed", "in part", "nowhere"]
        def best(name, address):
            # A name can be declared more than once: the best answer counts.
            forms = [where(v, address) for v in concrete.get(name, [])]
            return min(forms, key=order.index) if forms else "nowhere"
        answers = {}
        for name in sorted(n for n in named if n in declared and any(before(v) for v in declared[n])):
            somewhere = sum(1 for address in body if best(name, address) not in ("nowhere", "in part"))
            answers[name] = (best(name, head), somewhere, name in concrete, role(name, text))
        # Registers that one instruction of the loop moves by a constant:
        # what a counter of the source becomes.
        writes = {}
        for address in body:
            op, args = at[address]
            if (r := outline.written(op, args)):
                writes.setdefault(r, []).append((op, args.split(",")))
        row["steps"] = sorted(
            r for r, ws in writes.items()
            if len(ws) == 1 and ws[0][0] == "addi" and ws[0][1][-2] == r and len(ws[0][1]) in (2, 3)
        )
        row["variables"] = answers
        # For a variable that is not found: what else points to it.
        def from_caller(name, level, steps=3):
            """The variable of the calling function that is given for a
            parameter, if the call names one, and where that is."""
            mine = by_offset.get(copies[level].origin(), copies[level])
            parameters = [v.name() for v in mine.children if v.tag == "DW_TAG_formal_parameter"]
            if level == 0 or name not in parameters:
                return None
            call = head_frames[level - 1]
            try:
                lines = blank(pathlib.Path(readable(call["FileName"])).read_text()).split("\n")
            except OSError:
                return None
            called = head_frames[level]["FunctionName"].split("::")[-1]
            written = " ".join(lines[call["Line"] - 1 : call["Line"] + 4])
            if not (m := re.search(rf"(\.)?\b{re.escape(called)}\s*\(", written)):
                return None
            given, depth_, start = [], 0, m.end()
            for at_, c in enumerate(written[m.end():], m.end()):
                if c in "([{":
                    depth_ += 1
                elif c in ")]}" and depth_ == 0:
                    given.append(written[start:at_])
                    break
                elif c in ")]}":
                    depth_ -= 1
                elif c == "," and depth_ == 0:
                    given.append(written[start:at_])
                    start = at_ + 1
            if m.group(1):
                given.insert(0, "")
            position = parameters.index(name)
            if position >= len(given):
                return None
            argument = re.sub(r"^&(mut\s+)?", "", given[position].strip())
            if not re.fullmatch(r"[A-Za-z_]\w*", argument):
                return f"the caller gives `{argument.strip()}`" if argument.strip() else None
            forms = [where(v, head) for v in variables(copies[level - 1]) if v.name() == argument]
            form = min(forms, key=order.index) if forms else "nowhere"
            if form not in ("nowhere", "in part"):
                return f"the caller's `{argument}` {form}"
            return from_caller(argument, level - 1, steps - 1) if steps else None

        def written_at(name):
            """The registers written by the instructions that have the line
            of an assignment to the variable."""
            lines = {first + n for n, line in enumerate(text.split("\n")) if re.search(rf"\b{name}\s*([-+*/|&^]|<<|>>)?=[^=]", line)}
            registers = set()
            for address in body:
                if len(frames[address]) == depth + 1 and frames[address][depth]["Line"] in lines:
                    if (r := outline.written(*at[address])):
                        registers.add(r)
            return sorted(registers)

        repairs = {}
        for name, (form, _, _, what) in answers.items():
            if form not in ("nowhere", "in part"):
                continue
            found = []
            if (caller := from_caller(name, depth)):
                found.append(caller)
            if what != "read only" and (registers := written_at(name)):
                found.append("its assignment writes " + ", ".join(registers))
            repairs[name] = found
        row["repairs"] = repairs
        rows.append(row)

    LOST = ("nowhere", "in part")

    def complete(row):
        return (
            row["kind"] != "no loop in the source"
            and row.get("variables") is not None
            and len(per_source[row["key"]]) == 1
            and all(form not in LOST for form, *_ in row["variables"].values())
        )

    out = [f"# What the debug information says at the loops of `{function}`", ""]
    out += ["| Loop at | Instructions | Loop of the source | In | Machine loops for it | Variables | Found at the first instruction | Not found there | What else points to those | Registers that step |", "|---|---|---|---|---|---|---|---|---|---|"]
    for row in rows:
        if row["kind"] == "no loop in the source":
            out.append(f'| {row["head"]:#x} | {row["size"]} | none; first instruction from `{row["line"]}`, called from `{row["from"]}` | {row["of"]} | | | | | | |')
            continue
        answers = row.get("variables") or {}
        found = ", ".join(f"`{v}` {form}" for v, (form, *_) in answers.items() if form not in LOST)
        def lost(v, form, somewhere, described, _):
            note = "in part" if form == "in part" else "no entry" if not described else f"at {somewhere} of {row['size']}" if somewhere else "at none"
            return f"`{v}` ({note})"
        missing = ", ".join(lost(v, *answer) for v, answer in answers.items() if answer[0] in LOST)
        out.append(f'| {row["head"]:#x} | {row["size"]} | `{row["source"]}` | {row["kind"]} | {len(per_source[row["key"]])} | {len(answers)} | {found} | {missing} | {"; ".join(f"`{v}`: {', '.join(r)}" for v, r in row.get("repairs", {}).items() if r)} | {", ".join(row.get("steps", []))} |')
    kinds = {}
    for row in rows:
        kinds[row["kind"]] = kinds.get(row["kind"], 0) + 1
    every = [form for row in rows for form, *_ in (row.get("variables") or {}).values()]
    inside = sum(1 for row in rows for form, somewhere, *_ in (row.get("variables") or {}).values() if form in LOST and somewhere)
    forms = {form: every.count(form) for form in sorted(set(every))}
    out += ["", f"Loops: {len(rows)}. By where the loop of the source is: " + ", ".join(f"{k} {n}" for k, n in sorted(kinds.items())) + "."]
    out += [f"Variables that the loops of the source name and that exist before them: {len(every)}. At the first instruction: " + ", ".join(f"{k} {n}" for k, n in forms.items()) + f". Of those not found there, {inside} are found at some instruction of the loop."]
    for part in ("core", "shell"):
        some = [form for row in rows if row["kind"] == part for form, *_ in (row.get("variables") or {}).values()]
        whole = sum(1 for row in rows if row["kind"] == part and complete(row))
        out += [f"In the {part}: {sum(1 for row in rows if row['kind'] == part)} loops, {whole} with every variable found; {len(some)} variables, {sum(1 for f in some if f not in LOST)} found."]
    for part in ("core", "shell"):
        for kind_ in ("counter", "result", "read only"):
            some = [(form, row) for row in rows if row["kind"] == part for form, _, _, r in (row.get("variables") or {}).values() if r == kind_]
            lost_ = [row for form, row in some if form in LOST]
            note = f"; of the {len(lost_)} not found, {sum(1 for row in lost_ if row['steps'])} are in a loop with a register that steps by a constant" if kind_ == "counter" else ""
            out += [f"In the {part}, {kind_}: {len(some)} variables, {len(some) - len(lost_)} found{note}."]
    for part in ("core", "shell"):
        some = [row for row in rows if row["kind"] == part]
        def pointed(row, name, what):
            return bool(row["repairs"].get(name)) or (what == "counter" and bool(row["steps"]))
        lost_ = [(row, name, what) for row in some for name, (form, _, _, what) in (row.get("variables") or {}).items() if form in LOST]
        whole = sum(1 for row in some if row.get("variables") is not None and all(form not in LOST or pointed(row, name, what) for name, (form, _, _, what) in row["variables"].items()))
        out += [f"In the {part}: of {len(lost_)} variables not found, something else points to {sum(1 for l in lost_ if pointed(*l))} (" + ", ".join(f"{k} {sum(1 for l in lost_ if l[2] == k and pointed(*l))} of {sum(1 for l in lost_ if l[2] == k)}" for k in ("counter", "result", "read only")) + f"); loops in which every variable is found or pointed to: {whole} of {len(some)}."]
    out += [f"Instructions in loops: {lined}, of them without a line of the source: {unlined}."]
    out += [f"Loops with one loop of the source, the only machine loop for it, and every variable found: {sum(map(complete, rows))} of {len(rows)}."]
    text = "\n".join(out) + "\n"
    if len(sys.argv) > 3:
        pathlib.Path(sys.argv[3]).write_text(text)
        # The same for a tool to read (`carried.py`).
        keep = [{k: row.get(k) for k in ("head", "kind", "source", "function", "variables", "repairs", "steps")} for row in rows]
        pathlib.Path(sys.argv[3]).with_suffix(".json").write_text(json.dumps(keep, indent=1))
    print(text)


if __name__ == "__main__":
    main()
