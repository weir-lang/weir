#!/usr/bin/env python3
"""Holds selfhost/encodings.weir's lines, on stdin, to llvm-mc: `<instruction>\\t<bytes>` each. With
the argument `aarch64`, selfhost/encodings_arm64.weir's, whose instructions are a word each.

    weir build selfhost/encodings.weir -o encodings && ./encodings | python3 scripts/encodings.py

A line whose bytes are not llvm-mc's is printed with them; exits 1 if there is one.
"""
import re
import subprocess
import sys

ARM = sys.argv[1:] == ["aarch64"]
lines = [l.rstrip("\n").split("\t") for l in sys.stdin if "\t" in l]
# The encoder leaves four bytes for a jump, where `llvm-mc` tries one.
text = "".join(re.sub(r"^(?=j\w+ m\d)", "{disp32} ", i) + "\n" for i, _ in lines)
X86 = ["--triple=x86_64-linux-gnu", "--x86-asm-syntax=intel", "--output-asm-variant=1"]
out = subprocess.run(
    ["llvm-mc", *(["--triple=aarch64-linux-gnu"] if ARM else X86), "--show-encoding"],
    input=("" if ARM else ".intel_syntax noprefix\n") + text,
    capture_output=True,
    text=True,
)
sys.stderr.write(out.stderr[:2000])
want = []


def word(bs):
    """The four bytes of an A64 instruction as a number; a bit a relocation fills is `A`, for 0."""
    n = 0
    for k, b in enumerate(bs):
        base, *_ = b.split("'")
        base = base.replace("A", "0") or "0"
        n |= int(base, 0) << 8 * k
    return f"{n:08x}"


for m in re.finditer(r"encoding: \[([^\]]*)\]", out.stdout):
    if ARM:
        want.append(word(m.group(1).split(",")))
        continue
    # A byte a relocation fills is `A`, alone or added to one.
    want.append("".join("00" if "A" == b[:1] or b.startswith("'A'") else re.search(r"0x[0-9a-f]{2}", b).group()[2:] for b in m.group(1).split(",")))
if len(want) != len(lines):
    sys.exit(f"{len(lines)} instructions, {len(want)} encodings")
bad = [(i, got, w) for (i, got), w in zip(lines, want) if got != w]
for i, got, w in bad[:60]:
    print(f"{i}: {got}, llvm-mc {w}")
print(f"{len(lines)} instructions, {len(bad)} differ")
sys.exit(bool(bad))
