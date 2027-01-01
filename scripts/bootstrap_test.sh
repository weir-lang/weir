#!/usr/bin/env bash
# scripts/bootstrap.py's choice of what makes weir1 (a second), with no build: the last weir made here, and
# the Rust one where there is none or where that one cannot; a weir asked for by name fails where it cannot.
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
python3 - "$here/scripts/bootstrap.py" <<'PY'
import contextlib, io, os, runpy, sys, tempfile

of = runpy.run_path(sys.argv[1])
Failed, first_weir = of["Failed"], of["first_weir"]

class Boot:
    """A bootstrap whose earlier weir works or not, and which writes down who was asked."""
    def __init__(self, works, dir):
        self.works, self.asked, self.by = works, os.path.join(dir, "asked"), []

    def first(self, by):
        self.by.append(by)
        if self.works:
            return "weir1"
        open(self.asked, "w").close()
        raise Failed("weir1: status 1\nerror[S-Builtin]: `op_recv` takes 2 arguments\n --> <std>/device.weir")

    def by_asm(self, weir):
        assert not os.path.exists(self.asked), "what the first try left is held against the second"
        self.by.append(weir)
        return "weir1"

def ran(works, last, named):
    built = []
    with tempfile.TemporaryDirectory() as dir, contextlib.redirect_stdout(io.StringIO()) as said:
        boot = Boot(works, dir)
        try:
            made = first_weir(boot, last, named, lambda: built.append(1) or "rust")
        except Failed:
            made = "failed"
    return made, boot.by, len(built), said.getvalue()

assert ran(True, "/a/weir", False) == ("weir1", ["/a/weir"], 0, "")
assert ran(True, None, False) == ("weir1", ["rust"], 1, "")
made, by, built, said = ran(False, "/a/weir", False)
assert (made, by, built) == ("weir1", ["/a/weir", "rust"], 1), (made, by, built)
assert said.count("\n") == 1 and "S-Builtin" in said and "the Rust weir makes the first one" in said, said
assert ran(False, "/a/weir", True) == ("failed", ["/a/weir"], 0, "")
PY
echo "bootstrap_test: ok"
