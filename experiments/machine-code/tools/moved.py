"""moved.py <From>=<To> ...: proofs written for functions of one build,
moved to the same functions in another build.

Each pair names two images that `image.py` made: of a function in the
first build, and of the same function in the second (`Kernel` and
`IpcCheck`, say); or two proofs without an image of their own, which use
those of other pairs. For a pair with a proof, `lean/MC/Proof/<From>.lean`,
the proof is written again as `lean/MC/Moved/<To>.lean`, with these
changes and no other:

- the names of the images and of the proofs, by the pairs;
- every address of an instruction, by where its function lies in the other
  build: the same distance from the entry of the image it is in. An address
  that lies in none of the images given stops the tool.

Nothing here says that the two functions are the same. That a function was
compiled alike in both builds, up to where it lies and where it calls, is
what Lean finds when it checks the moved proof against the bytes of the
second build; this tool only writes the text. A control moves every
address two bytes too far: Lean must refuse it.

The namespace stays `MC.Proof.<To>`, so names resolve as they did in the
original."""
import pathlib
import re
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent.parent
ADDRESS = re.compile(r"0x800[0-9a-f]{5}")


def image(name):
    """Where the image `name` begins, and how many bytes it has."""
    text = (HERE / f"lean/MC/Image/{name}Bytes.lean").read_text()
    entry = int(re.search(r"def entry : Word := (0x[0-9a-f]+)#32", text).group(1), 16)
    body = text.split("def code", 1)[1]
    return entry, len(re.findall(r"0x[0-9a-f]{2}\b", body))


class Move:
    def __init__(self, pairs):
        self.pairs = pairs
        self.places = []
        for old, new in pairs:
            has = [(HERE / f"lean/MC/Image/{x}Bytes.lean").exists() for x in (old, new)]
            if not any(has):
                continue
            if not all(has):
                raise ValueError(f"no image of `{old if not has[0] else new}`")
            (a, n), (b, m) = image(old), image(new)
            if n != m:
                raise ValueError(f"`{old}` has {n} bytes, `{new}` {m}")
            self.places.append((a, n, b))

    def address(self, text, wrong):
        a = int(text, 16)
        for start, n, there in self.places:
            if start <= a <= start + n:
                return f"{a - start + there + (2 if wrong else 0):#x}"
        raise ValueError(f"{text} lies in none of the images")

    def text(self, old, new, wrong=False):
        text = (HERE / f"lean/MC/Proof/{old}.lean").read_text()
        moved = {o for o, _ in self.pairs if (HERE / f"lean/MC/Proof/{o}.lean").exists()}
        # Longest names first, so that `Kernel` does not take a part of `KernelGet`.
        for o, n in sorted(self.pairs, key=lambda p: -len(p[0])):
            text = re.sub(rf"\bMC\.Image\.{o}\b", f"MC.Image.{n}", text)
            if o in moved:
                text = re.sub(rf"^import MC\.Proof\.{o}$", f"import MC.Moved.{n}", text, flags=re.M)
            text = re.sub(rf"(?<![\w.]){o}(?=\.\w)", n, text)
            text = re.sub(rf"(?<=MC\.Proof\.){o}\b", n, text)
            text = re.sub(rf"(?<=Image\.){o}\b", n, text)
        text = ADDRESS.sub(lambda m: self.address(m.group(0), wrong), text)
        head = (f"/-! Moved by `tools/moved.py` from `MC/Proof/{old}.lean` to the "
                f"bytes of `{new}`. -/\n\n")
        lines = text.split("\n")
        last_import = max(i for i, l in enumerate(lines) if l.startswith("import "))
        return "\n".join(lines[:last_import + 1]) + "\n\n" + head + "\n".join(lines[last_import + 1:]).lstrip("\n")


def accepted(module, text):
    file = HERE / f"lean/{module}.lean"
    file.parent.mkdir(parents=True, exist_ok=True)
    file.write_text(text)
    done = subprocess.run([HERE / "check.sh", module], capture_output=True, text=True)
    out = done.stdout + done.stderr
    yes = done.returncode == 0 and "error" not in out and "sorry" not in out
    if not yes:
        file.rename(file.with_suffix(".refused"))
    return yes


def control(module, text):
    yes = accepted(module + "Wrong", text)
    for left in (HERE / f"lean/{module}Wrong.lean", HERE / f"lean/{module}Wrong.refused"):
        left.unlink(missing_ok=True)
    return "refused" if not yes else "ACCEPTED"


def order(pairs):
    """The pairs with a proof, each after those whose proofs it imports."""
    proofs = {o: n for o, n in pairs if (HERE / f"lean/MC/Proof/{o}.lean").exists()}
    needs = {o: set(re.findall(r"^import MC\.Proof\.(\w+)$",
                               (HERE / f"lean/MC/Proof/{o}.lean").read_text(), re.M)) & proofs.keys()
             for o in proofs}
    done = []
    while len(done) < len(proofs):
        ready = [o for o in proofs if o not in done and needs[o] <= set(done)]
        if not ready:
            raise ValueError("the proofs import each other")
        done += sorted(ready)
    return [(o, proofs[o]) for o in done]


def main():
    pairs = [tuple(a.split("=")) for a in sys.argv[1:]]
    print("| Proof | Moved to | Said by Lean | Moved two bytes too far |\n|---|---|---|---|")
    try:
        move = Move(pairs)
        todo = order(pairs)
    except ValueError as why:
        print(f"| | | {why} | |")
        sys.exit(1)
    failed = False
    for old, new in todo:
        module = f"MC/Moved/{new}"
        try:
            text, wrong_text = move.text(old, new), move.text(old, new, wrong=True)
        except ValueError as why:
            print(f"| `{old}` | `{new}` | {why} | |", flush=True)
            failed = True
            continue
        yes = accepted(module, text)
        wrong = control(module, wrong_text) if yes else ""
        print(f"| `{old}` | `{new}` | {'proven' if yes else 'refused'} | {wrong} |", flush=True)
        failed |= not yes or wrong == "ACCEPTED"
    sys.exit(failed)


if __name__ == "__main__":
    main()
