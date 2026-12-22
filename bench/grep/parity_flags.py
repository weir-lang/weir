#!/usr/bin/env python3
"""What wgrep prints for ripgrep's options against what ripgrep prints: random sets of options,
patterns and small files, compared byte for byte, stdout and status.

  bench/grep/parity_flags.py WGREP RG [CASES [SEED]]     (default 3000 cases, seed 1)

Files named on the command line are compared in order; a walk's by the parts each file printed,
since a directory lists its files in any order. Prints each difference and exits 1 when there is
one. RG is ripgrep 16.0.0 (README.md).
"""
import os
import random
import subprocess
import sys
import tempfile

wgrep, rg = (os.path.realpath(p) for p in sys.argv[1:3])
cases = int(sys.argv[3]) if len(sys.argv) > 3 else 3000
rng = random.Random(int(sys.argv[4]) if len(sys.argv) > 4 else 1)

WORDS = ["fn", "Fn", "a", "ab", "x", "foo_bar", "é", "É", "(", "-", " ", "  ", "1", "fnfn", "\t"]
# Not `\\A` and `\\z`: ripgrep takes each line for its haystack to find a match, but the whole buffer
# to colour one, so it colours none past the first line.
PATTERNS = ["fn", "Fn", "a", "a*", "x|fn", "^", "$", "^$", r"\bfn\b", r"\w+", "[^a]", r"\s", "é",
            "b.", "fn$", "^a", "zzz", "(a)(b)?", "x*$", r"\Sn", "f(?:n)"]
LITERALS = ["fn", "(", "a", "é", "Fn", "- "]
# Each an option set drawn alone, some with a number.
MODES = [[], [], [], [], [], ["-c"], ["--count-matches"], ["-l"], ["--files-without-match"], ["-q"],
         ["-c", "--include-zero"], ["-o"], ["-o"], ["--vimgrep"], ["-c", "-o"]]
MORE = [["-n"], ["-N"], ["--column"], ["-H"], ["-I"], ["--heading"], ["--no-heading"], ["-p"],
        ["--color=always"], ["--color=always"], ["--color=never"], ["--color", "ansi"], ["-0"],
        ["-v"], ["-i"], ["-S"], ["-s"], ["-w"], ["-x"], ["-A#"], ["-B#"], ["-C#"], ["-C", "#"],
        ["-m#"], ["-a"], ["--no-mmap"]]


def text():
    lines = ["".join(rng.choice(WORDS) for _ in range(rng.randrange(5)))
             for _ in range(rng.choice([0, 1, 3, 8, 20]))]
    return "\n".join(lines) + ("\n" if lines and rng.random() < 0.8 else "")


def options():
    out = list(rng.choice(MODES))
    for _ in range(rng.choice([0, 1, 1, 2, 3, 4])):
        out += [o.replace("#", str(rng.randrange(4))) for o in rng.choice(MORE)]
    fixed = rng.random() < 0.15
    source = LITERALS if fixed else PATTERNS
    out += ["-F"] if fixed else []
    if rng.random() < 0.2:
        return out + [w for _ in range(2) for w in ("-e", rng.choice(source))]
    return out + ["-e", rng.choice(source)]


def run(tool, args, cwd):
    p = subprocess.run([tool, *args], cwd=cwd, capture_output=True, stdin=subprocess.DEVNULL)
    return p.stdout, p.returncode


def astray(options):
    """Whether ripgrep 16 goes wrong past `-m`'s last line, with lines around it to print: under
    `-v` it panics or prints lines before one it never takes, and `-c` counts the ones after."""
    has = lambda *cs: any(o.startswith(cs) for o in options)
    if not has("-m"):
        return False
    return has("-v") and has("-A", "-B", "-C") or has("-c", "--count") and has("-A", "-C")


status = 0
skipped = 0
with tempfile.TemporaryDirectory(dir=os.environ.get("TMPDIR")) as top:
    os.mkdir(os.path.join(top, "d"))
    names = ["one", "two.rs", "d/three.c", "d/four"]
    for case in range(cases):
        if case % 20 == 0:
            for name in names:
                with open(os.path.join(top, name), "w") as f:
                    f.write(text())
        opts = options()
        if astray(opts):
            skipped += 1
            continue
        walk = rng.random() < 0.3
        if walk:
            glob = rng.choice([[], ["-g", "*.rs"], ["-g", "!d"], ["-tc"], ["-Trust"], ["-g", "d/**"]])
            # One file a run beneath a directory, so no order is left to choose.
            paths = [rng.choice(["d", "."])]
            opts += glob + ["-g", rng.choice(["!four", "!three.c"])] + ["-g", "!one"]
        else:
            paths = rng.sample(names, rng.choice([1, 1, 2, 3]))
        want = run(rg, ["--no-config", "-j1", "--no-ignore-global", "--no-ignore-parent",
                        "--sort=path", *opts, *paths], top)
        for jobs in ["-j1", "-j3"]:
            got = run(wgrep, [jobs, *opts, *paths], top)
            same = got == want
            if not same and (walk or jobs != "-j1") and got[1] == want[1]:
                same = sorted(got[0].splitlines()) == sorted(want[0].splitlines())
            if not same:
                status = 1
                print(f"parity: {' '.join([jobs, *opts, *paths])!r}: wgrep differs from rg")
                print(f"  rg    {want[1]} {want[0]!r}\n  wgrep {got[1]} {got[0]!r}")
                for name in names:
                    print(f"  {name}: {open(os.path.join(top, name), 'rb').read()!r}")
                break
print(f"parity: {cases} sets of options, {skipped} left out where rg goes wrong: "
      + ("wgrep differs" if status else "wgrep prints what rg prints"))
sys.exit(status)
