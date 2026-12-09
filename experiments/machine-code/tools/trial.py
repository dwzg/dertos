"""Checks changed copies of proof files, apart from the real ones.

A trial is a directory in place of `lean/` (`MC_OVER` of `check.sh`): it has
a copy of what Lean made of the real files, and the changed file. The real
files, and what was checked of them, are not touched, so trials can run at
the same time: as many as `DERTOS_JOBS` says.

Lean also rejects a file that it cannot check at all. So every tool first
tries a file with nothing changed (`NOTHING`), which must pass. And a check
that does not end has said nothing: a wrong statement counts as refused
only when Lean has ended and said no.
"""
import concurrent.futures
import os
import pathlib
import shutil
import subprocess
import tempfile

HERE = pathlib.Path(__file__).resolve().parent.parent
JOBS = int(os.environ.get("DERTOS_JOBS", "1"))

# The case in which nothing is changed.
NOTHING = ("nothing", [])


class Trial:
    """The proofs with `text` in place of the file of `module`."""

    def __init__(self, module, text):
        self.over = tempfile.TemporaryDirectory()
        over = pathlib.Path(self.over.name)
        shutil.copytree(HERE / "lean/build", over / "build")
        source = over / f"{module}.lean"
        source.parent.mkdir(parents=True)
        source.write_text(text)

    def verdict(self, module, seconds):
        """`True` if Lean accepts `module` here, `False` if it refuses it,
        `None` if the check has not ended after `seconds`."""
        env = {**os.environ, "MC_OVER": self.over.name}
        try:
            run = subprocess.run([HERE / "check.sh", module], capture_output=True, text=True,
                                 timeout=seconds, env=env)
        except subprocess.TimeoutExpired:
            return None
        out = run.stdout + run.stderr
        return run.returncode == 0 and "error" not in out and "sorry" not in out

    def passes(self, module, seconds):
        """Whether Lean accepts `module` here within `seconds`."""
        return self.verdict(module, seconds) is True


def each(cases, verdict):
    """`verdict(case)` for every case, in their order, `JOBS` at once."""
    with concurrent.futures.ThreadPoolExecutor(JOBS) as pool:
        yield from pool.map(verdict, cases)
