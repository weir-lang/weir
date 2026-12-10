#!/usr/bin/env bash
# `scripts/guarantees.py --check` (a few seconds): over a scratch copy of what it reads it passes, and
# it refuses, naming the line, each seeded fault: a stale number in docs/guarantees.md's generated
# block, a corpus case added under it, a cited theorem gone from model/KW, a monitor with no row;
# and over this tree's public pages (scripts/pages.py) it passes, and refuses a marked count edited
# by hand, a std module added, a link to a missing file, heading or private record, and a "no `sorry`"
# beside a `sorry`; `--write`'s rewrite puts the edited count back.
set -euo pipefail
cd "$(dirname "$0")/.."
scratch=$(mktemp -d "${TMPDIR:-/var/tmp}/guarantees-test.XXXXXX")
trap 'rm -rf "$scratch"' EXIT
mkdir -p "$scratch/docs" "$scratch/model" "$scratch/tests"
cp docs/guarantees.md docs/core.md "$scratch/docs/"
cp model/inside.txt "$scratch/model/"
cp -a --reflink=auto model/KW "$scratch/model/"
cp -a --reflink=auto tests/corpus "$scratch/tests/"
cp -a --reflink=auto tests/surface "$scratch/tests/"
python3 - "$scratch" <<'EOF'
import re
import shutil
import sys
from pathlib import Path

sys.path.insert(0, "scripts")
import guarantees

scratch = Path(sys.argv[1])
doc = scratch / guarantees.DOC

def fail(msg):
    print(f"guarantees_test: {msg}", file=sys.stderr)
    sys.exit(1)

def refused(what, pattern):
    found = guarantees.findings(scratch)
    if not any(re.search(pattern, p) for p in found):
        fail(f"{what}: not refused as `{pattern}`: {found}")
    print(f"guarantees_test: {what}: {next(p for p in found if re.search(pattern, p))}")

if guarantees.findings(scratch):
    fail(f"the clean copy was refused: {guarantees.findings(scratch)}")
clean = doc.read_text()

# A stale number: the linear row's case count one higher.
lines = clean.splitlines()
n = next(i for i, l in enumerate(lines) if l.startswith("| 8.3 | `linear` | "))
cells = lines[n].split(" | ")
cells[2] = str(int(cells[2]) + 1)
lines[n] = " | ".join(cells)
doc.write_text("\n".join(lines) + "\n")
refused("a stale number", rf"^docs/guarantees\.md:{n + 1}: stale generated line")
doc.write_text(clean)

# A new reject case under the monitor: the block no longer counts what the corpus holds.
case = scratch / "tests/corpus/reject/R-guarantees-test-seeded.w"
case.write_text("//~ ERROR R-Linear @1\n//~ UNCHECKED violation linear\nfn main() -> Int { 0 }\n")
refused("a case added", rf"^docs/guarantees\.md:{n + 1}: stale generated line")
case.unlink()

# A cited theorem gone from model/KW.
step = scratch / "model/KW/Soundness/Step.lean"
step.write_text(step.read_text().replace("theorem w4_sound ", "theorem w4_sound_renamed "))
refused("a missing theorem", r"^docs/guarantees\.md:\d+: cites `theorem w4_sound`, which is no theorem")
shutil.copy("model/KW/Soundness/Step.lean", step)

# A monitor of core.md §8 with no row.
doc.write_text(clean.replace("### 8.21 lock-thread\n", ""))
refused("a monitor with no row", r"§8\.21 `lock-thread` is a monitor with no row")
doc.write_text(clean)

# A surface program of model/inside.txt gone: the Kernel W sentence no longer counts it.
inside = (scratch / "model/inside.txt").read_text().splitlines()
gone = scratch / "tests" / next(l.strip() for l in inside if l.startswith("surface/"))
saved = gone.read_bytes()
gone.unlink()
refused("a surface program gone", r"^docs/guarantees\.md:\d+: stale generated line")
gone.write_bytes(saved)

# The public pages: clean over this tree, then each fault planted through `texts` or `vals`.
import pages

here = Path(".").resolve()
if pages.findings(here):
    fail(f"this tree's pages were refused: {pages.findings(here)}")

def page_refused(what, pattern, **kw):
    found = pages.findings(here, **kw)
    if not any(re.search(pattern, p) for p in found):
        fail(f"{what}: not refused as `{pattern}`: {found}")
    print(f"guarantees_test: {what}: {next(p for p in found if re.search(pattern, p))}")

readme = Path("README.md").read_text()
vals = pages.values(here)
line = next(n for n, l in enumerate(readme.splitlines(), 1) if "<!-- n:accept -->" in l)
edited = readme.replace(f"<!-- n:accept -->{vals['accept']}<!-- /n -->", "<!-- n:accept -->1<!-- /n -->", 1)
page_refused("a count edited by hand", rf"^README\.md:{line}: `accept` is `1`, the tree gives", texts={"README.md": edited})
if pages.rewrite(edited, vals) != readme:
    fail("--write's rewrite did not put the edited count back")
more = dict(vals, **{"std-modules": str(int(vals["std-modules"]) + 1)})
page_refused("a std module added", r"^playground/landing/index\.html:\d+: `std-modules` is", vals=more)
page_refused("an unknown key", r"^README\.md:\d+: marker `n:nope` names no count",
             texts={"README.md": readme + "\n<!-- n:nope -->1<!-- /n -->\n"})
page_refused("a missing file", r"^README\.md:\d+: link `docs/nope\.md` names `docs/nope\.md`, which does not exist",
             texts={"README.md": readme + "\n[x](docs/nope.md)\n"})
page_refused("a missing heading", r"^README\.md:\d+: link `docs/roadmap\.md#nope`: `docs/roadmap\.md` has no heading",
             texts={"README.md": readme + "\n[x](docs/roadmap.md#nope)\n"})
# A private record: a symbolic link into weir-dev where the records are linked in, absent elsewhere.
page_refused("a private record", r"^CONTRIBUTING\.md:\d+: link `docs/decisions\.md` (passes through|names)",
             texts={"CONTRIBUTING.md": Path("CONTRIBUTING.md").read_text() + "\n[x](docs/decisions.md)\n"})
(scratch / "README.md").write_text("Proved in Lean (no `sorry`).\n")
(scratch / "model/KW/Planted.lean").write_text("theorem planted : True := sorry\n")
refused("a sorry", r"^README\.md: says no `sorry`, but model/KW holds 1")
EOF
echo "guarantees_test: ok"
