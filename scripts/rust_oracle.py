#!/usr/bin/env python3
"""The Rust oracle: Rust's own borrow-checker and Miri aliasing tests, translated to Weir, judged
by weir's checker and monitors and compared with Rust's verdict (docs/research/rust-oracle.md).

usage:
  rust_oracle.py triage <rust-checkout> <out-dir>   the mechanical first pass over the sources
  rust_oracle.py run [--weir BIN] [--jobs N] [file…] classify every translation, print the table
  rust_oracle.py check [--weir BIN] [--jobs N]       run, and fail when a class moved from
                                                    tests/rust-oracle/expected.tsv
  rust_oracle.py bless [--weir BIN] [--jobs N]       run, and write expected.tsv

Each translation `tests/rust-oracle/<suite>/<name>.weir` opens with a header:
  // rust: <path in rust-lang/rust> @ <commit>
  // rust-verdict: reject E0499[,E0502] | accept | ub stacked,tree | pass
  // translation: faithful           (or)   // adapted: <what differs, why the fact is the same>

The classes (rust-oracle.md "Classes"): the checker's verdict, the rules it reports, and the
first monitor `weir run` and `weir explore` fire (checked when accepted, `--unchecked` when
rejected), against Rust's verdict and whether the file has an `unsafe` block.
"""

import concurrent.futures
import os
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SUITE = ROOT / "tests" / "rust-oracle"
EXPECTED = SUITE / "expected.tsv"
FUEL = "300000"
TIMEOUT = 120
COLUMNS = ["file", "rust", "weir", "rules", "monitor", "class"]


def header(text):
    """The header fields of a translation: `rust`, `rust-verdict`, `translation`/`adapted`."""
    h = {}
    for line in text.splitlines():
        m = re.match(r"//\s*(rust|rust-verdict|translation|adapted):\s*(.*)$", line)
        if m:
            h[m.group(1)] = m.group(2).strip()
        elif line.strip() and not line.startswith("//"):
            break
    return h


def rust_verdict(field):
    """`reject`, `accept` or `ub`, from the header's `rust-verdict` (`pass` is Miri's accept)."""
    word = field.split()[0] if field else ""
    return {"reject": "reject", "accept": "accept", "pass": "accept", "ub": "ub"}.get(word)


def sh(cmd):
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, timeout=TIMEOUT, cwd=ROOT)
        return p.returncode, p.stdout + p.stderr
    except subprocess.TimeoutExpired:
        return 124, "timeout"


def monitor(weir, path, unchecked):
    """The first monitor a run or an exploration of `path` fires, `-` when none, `?` when
    neither ended conclusively nor fired."""
    flag = ["--unchecked"] if unchecked else []
    seen = []
    for cmd in (["run"], ["explore", "--jobs", "1"]):
        code, out = sh([weir, *cmd, *flag, "--max-fuel", FUEL, str(path)])
        m = re.search(r"violation\[([\w-]+)\]|^(ill-formed):", out, re.M)
        if m:
            return m.group(1) or m.group(2)
        seen.append(code)
    return "-" if any(c in (0, 9) for c in seen) else "?"


def classify(weir, path):
    text = path.read_text()
    h = header(text)
    rust = rust_verdict(h.get("rust-verdict", ""))
    rel = f"{path.parent.name}/{path.name}"
    if rust is None or "rust" not in h or not ("translation" in h or "adapted" in h):
        return [rel, "?", "?", "-", "-", "BAD-HEADER"]
    unsafe = re.search(r"\bunsafe\b", re.sub(r"//.*", "", text)) is not None
    code, out = sh([weir, "check", str(path)])
    if code == 0:
        mon = monitor(weir, path, unchecked=False)
        if mon not in ("-", "?"):
            cls = ("UNSAFE-AGREE" if rust == "ub" else "UNSAFE-STRICTER") if unsafe else "HOLE"
        elif rust == "accept":
            cls = "AGREE-ACCEPT"
        elif rust == "ub" and unsafe:
            cls = "MONITOR-GAP"
        else:
            cls = "ADMITS-MORE"
        return [rel, rust, "accept", "-", mon, cls]
    if code != 1:
        return [rel, rust, f"exit{code}", "-", "-", "ERROR"]
    rules = sorted(set(re.findall(r"error\[([\w-]+)\]", out))) or ["?"]
    mon = monitor(weir, path, unchecked=True)
    if rust == "accept":
        cls = "PRECISION" if mon in ("-", "?") else "MODEL-STRICTER"
    else:
        cls = "AGREE-REJECT"
    return [rel, rust, "reject", ",".join(rules), mon, cls]


def files(args):
    if args:
        return [Path(a).resolve() for a in args]
    return sorted(SUITE.rglob("*.weir"))


def table(argv):
    weir = str(ROOT / "target" / "release" / "weir")
    jobs = 4
    rest = []
    it = iter(argv)
    for a in it:
        if a == "--weir":
            weir = next(it)
        elif a == "--jobs":
            jobs = int(next(it))
        else:
            rest.append(a)
    todo = files(rest)
    with concurrent.futures.ThreadPoolExecutor(jobs) as pool:
        return list(pool.map(lambda p: classify(weir, p), todo))


def write(rows, out):
    out.write("\t".join(COLUMNS) + "\n")
    for r in rows:
        out.write("\t".join(r) + "\n")


def summary(rows):
    counts = {}
    for r in rows:
        suite = r[0].split("/")[0]
        counts.setdefault(suite, {}).setdefault(r[5], 0)
        counts[suite][r[5]] += 1
    for suite, c in sorted(counts.items()):
        print(f"{suite}: " + ", ".join(f"{k} {v}" for k, v in sorted(c.items())), file=sys.stderr)


def check(argv):
    rows = table(argv)
    summary(rows)
    want = {}
    for line in EXPECTED.read_text().splitlines()[1:]:
        f = line.split("\t")
        want[f[0]] = f
    got = {r[0]: r for r in rows}
    moved = []
    for name in sorted(set(want) | set(got)):
        w, g = want.get(name), got.get(name)
        if w is None or g is None or w[5] != g[5] or w[3] != g[3]:
            moved.append(f"{name}: expected {w and '/'.join(w[2:])}, got {g and '/'.join(g[2:])}")
    bad = [r[0] for r in rows if r[5] in ("ERROR", "BAD-HEADER")]
    for m in moved:
        print("MOVED " + m)
    for b in bad:
        print("BROKEN " + b)
    print(f"rust-oracle: {len(rows)} files, {len(moved)} moved, {len(bad)} broken")
    return 1 if moved or bad else 0


# --- triage: the mechanical first pass -------------------------------------------------------

DIRS = [
    "tests/ui/borrowck",
    "tests/ui/nll",
    "tests/ui/moves",
    "tests/ui/span",
    "tests/ui/closures",
    "src/tools/miri/tests/fail/stacked_borrows",
    "src/tools/miri/tests/fail/tree_borrows",
    "src/tools/miri/tests/fail/both_borrows",
    "src/tools/miri/tests/pass/stacked_borrows",
    "src/tools/miri/tests/pass/tree_borrows",
    "src/tools/miri/tests/pass/both_borrows",
]

# A test exercising one of these has no Weir counterpart (first match names the reason).
SKIPS = [
    ("aux", r"//@\s*aux-|extern crate|/auxiliary/"),
    ("unstable", r"#!\[feature"),
    ("async", r"\basync\b|\.await\b|\bCoroutine\b|\bcoroutine\b|\byield\b"),
    ("pin", r"\bPin<|\bpin!|UnsafePinned"),
    ("macro", r"macro_rules!"),
    ("ice", r"//@\s*known-bug|//@\s*failure-status|//@\s*rustc-env|-Z\s*treat-err"),
    ("lifetime", r"'\w+\s*:\s*'\w+|for<'|\+\s*'\w+|'static\s*\+|impl\s+Trait\s*\+\s*'|: 'static\b"),
    ("const", r"\bconst\s+fn\b|\bstatic\s+mut\b|\bconst\s+\w+\s*:\s*&"),
    ("threads", r"std::thread|thread::spawn|\bAtomic\w+"),
    ("ffi", r"extern\s+\"C\"|c_variadic|VaList"),
    ("panic", r"catch_unwind|panic::"),
]

# Only the closures and span tests about captures and borrows are in scope.
SCOPED = {
    "tests/ui/closures": r"captur|borrow|2229|mut|move|upvar|alias|disjoint|ref",
    "tests/ui/span": r"borrow|move|mut|ref|alias",
}


def ui_verdict(rs, text):
    """Rust's verdict of a ui test: (`reject`, codes) or (`accept`, ``), or None if mixed."""
    revs = re.search(r"//@\s*revisions:\s*(.*)", text)
    pass_ = re.search(r"//@\s*(check|run|build)-pass", text)
    err = re.search(r"//~[^\n]*ERROR", text)
    stderr = list(rs.parent.glob(rs.stem + "*.stderr"))
    codes = set()
    for s in stderr:
        codes |= set(re.findall(r"^error\[(E\d+)\]", s.read_text(errors="replace"), re.M))
    if revs:
        # A revision-only expectation (`//@[polonius] check-pass`) differs by revision: the
        # NLL one (`nll`, `edition2024`, the default) is Rust's verdict, since Weir's is NLL's.
        pass_ = re.search(r"//@\s*(check|run|build)-pass", text)
        err = re.search(r"//~(?!\[)[^\n]*ERROR|//~\[(nll|edition2024|current|e2021)[^\]]*\][^\n]*ERROR", text)
    if err or (stderr and codes and not pass_):
        return "reject", ",".join(sorted(codes)) or "-"
    if pass_:
        return "accept", ""
    if not stderr:
        return "accept", ""  # an ui test with no errors expected and no stderr compiles
    return None


def triage(argv):
    rust, out = Path(argv[0]), Path(argv[1])
    out.mkdir(parents=True, exist_ok=True)
    cands, skips = [], []
    for d in DIRS:
        for rs in sorted((rust / d).rglob("*.rs")):
            rel = rs.relative_to(rust).as_posix()
            text = rs.read_text(errors="replace")
            scope = SCOPED.get(d)
            if scope and not re.search(scope, rel.split("/", 3)[3], re.I):
                skips.append((rel, "scope"))
                continue
            reason = next((r for r, pat in SKIPS if re.search(pat, text) or re.search(pat, rel)), None)
            if reason:
                skips.append((rel, reason))
                continue
            if "/miri/" in rel:
                verdict = ("ub", "") if "/fail/" in rel else ("pass", "")
                if "/fail/" in rel and "stacked_borrows" in rel:
                    verdict = ("ub", "stacked")
                elif "/fail/" in rel and "tree_borrows" in rel:
                    verdict = ("ub", "tree")
                elif "/fail/" in rel:
                    verdict = ("ub", "stacked,tree")
            else:
                verdict = ui_verdict(rs, text)
                if verdict is None:
                    skips.append((rel, "verdict"))
                    continue
            cands.append((rel, verdict[0], verdict[1], len(text.splitlines())))
    with open(out / "candidates.tsv", "w") as f:
        for c in cands:
            f.write("\t".join(map(str, c)) + "\n")
    with open(out / "mechanical-skips.tsv", "w") as f:
        for s in skips:
            f.write("\t".join(s) + "\n")
    print(f"triage: {len(cands)} candidates, {len(skips)} skipped", file=sys.stderr)
    by = {}
    for _, r in skips:
        by[r] = by.get(r, 0) + 1
    print("skipped: " + ", ".join(f"{k} {v}" for k, v in sorted(by.items())), file=sys.stderr)
    return 0


def main():
    if len(sys.argv) < 2:
        print(__doc__, file=sys.stderr)
        return 2
    cmd, argv = sys.argv[1], sys.argv[2:]
    if cmd == "triage":
        return triage(argv)
    if cmd == "run":
        rows = table(argv)
        write(rows, sys.stdout)
        summary(rows)
        return 0
    if cmd == "check":
        return check(argv)
    if cmd == "bless":
        rows = table(argv)
        with open(EXPECTED, "w") as f:
            write(rows, f)
        summary(rows)
        return 0
    print(__doc__, file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main())
