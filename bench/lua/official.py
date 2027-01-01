#!/usr/bin/env python3
"""Lua's own tests, the files of them that ask for nothing the interpreter lacks.

    bench/lua/official.py ./lua            all of FILES
    bench/lua/official.py ./lua pm math    these

The tests (https://www.lua.org/tests/, MIT licence) are fetched once into $OUT (default target/lua) and
checked against the sum below. A file is one long script that stops at its first failed assertion, and
nearly every one uses `load`, a coroutine or the C library somewhere. So it is cut into its statements,
each run by itself and every assertion told by its line: what fails here and not in lua5.4 is shown.
Needs `lua5.4` and `luac5.4`. Exit status: 0 when nothing more fails than KNOWN.
"""
import hashlib
import os
import re
import subprocess
import sys
import tarfile
import urllib.request
from pathlib import Path

OUT = Path(os.environ.get("OUT", "target/lua"))
NAME = "lua-5.4.7-tests"
URL = f"https://www.lua.org/tests/{NAME}.tar.gz"
SUM = "8a4898ffe4c7613c8009327a0722db7a41ef861d526c77c5b46114e59ebf811e"
FILES = ["bitwise", "calls", "constructs", "errors", "events", "goto", "literals", "locals",
         "math", "nextvar", "pm", "sort", "strings", "vararg"]

# What a file finds in place of what the interpreter lacks, which fails where it is called.
PRELUDE = """local print0 = print
local function FAIL(n) print0("line " .. n) end
local function assertL(n, c, ...) if not c then FAIL(n) end return c, ... end
_soft, _port, T = true, true, nil
local lacks = function() error("not in this interpreter", 0) end
load, loadstring, dofile, loadfile = lacks, lacks, lacks, lacks
debug = { getinfo = function() return { currentline = 0 } end, sethook = lacks, traceback = function(m) return m end }
coroutine = setmetatable({}, { __index = function() return lacks end })
utf8 = { char = string.char, charpattern = "." }
string.packsize = function() return 8 end
string.pack, string.unpack, string.dump = lacks, lacks, lacks
package = package or { loaded = { _G = _G, string = string, table = table, math = math }, preload = {} }
package.loaded.package = package
require = function(n) if n == "debug" then return debug end lacks() end
local print = function() end
"""


def parses(source):
    return subprocess.run(["luac5.4", "-p", "-"], input=source.encode("latin1"),
                          capture_output=True).returncode == 0


# What no piece may have: the parser refuses it, and all of the file with it.
REFUSED = re.compile(r"<\s*close\s*>|\b_ENV\b")

# The tests' own function for errors, made to tell which one it was given.
CHECK = re.compile(r"local function checkerror \(msg, f, \.\.\.\).*?\nend\n", re.S)
TOLD = """local function checkerror (msg, f, ...) local s, err = pcall(f, ...) if s or not string.find(tostring(err), msg) then print0("line 0 " .. msg .. " | " .. tostring(err)) end end"""


def pieces(source):
    """`source` cut into statements, each protected; a variable they share is declared outside."""
    source = CHECK.sub(lambda m: TOLD + "\n" * m[0].count("\n"), source)
    lines = source.split("\n")
    if lines[0].startswith("#"):
        lines[0] = ""
    lines = [re.sub(r"(?<![\w.:\"'])assert\s*\(", f"assertL({i + 1},", x) for i, x in enumerate(lines)]
    out, i = [PRELUDE], 0
    while i < len(lines):
        j = i
        while j < len(lines) and not parses("local function f(...) end " + "\n".join(lines[i:j + 1])):
            j += 1
        if j == len(lines):
            print(f"  cannot cut it after line {i + 1}")
            break
        text = "\n".join(lines[i:j + 1])
        first = next((x.strip() for x in text.split("\n") if x.strip() and not x.strip().startswith("--")), "")
        shared = re.match(r"(?:\s*--[^\n]*\n|\s)*local\s+([\w\s,]+?)\s*=(.*)", text, re.S)
        if REFUSED.search(text):
            print(f"  left out: line {i + 1}, which has {REFUSED.search(text)[0]}")
        elif shared:
            out.append(f"local {shared[1]} do local ok_, m_ = pcall(function(...) {shared[1]} = {shared[2]}\n end) "
                       f"if not ok_ then print0('line {i + 1}', m_) end end")
        elif first.startswith("local"):
            out.append(text)
        elif first and not first.startswith("return"):
            out.append(f"do local ok_, m_ = pcall(function(...) {text}\n end) "
                       f"if not ok_ then print0('line {i + 1}', m_) end end")
        i = j + 1
    return "\n".join(out)


def failures(command):
    try:
        p = subprocess.run(command, capture_output=True, timeout=300)
    except subprocess.TimeoutExpired:
        return {"no end": ""}
    found = {}
    for x in (p.stdout + p.stderr).decode("latin1").split("\n"):
        line = re.match(r"line (\d+)\s*(.*)", x)
        if line:
            found[int(line[1]) or line[2].split(" | ")[0]] = line[2]
        elif x.startswith(("lua", "halt")):
            found[x] = ""
    return found


def fetched():
    root = OUT / NAME
    if not root.is_dir():
        OUT.mkdir(parents=True, exist_ok=True)
        archive = OUT / f"{NAME}.tar.gz"
        if not archive.exists():
            urllib.request.urlretrieve(URL, archive)
        if hashlib.sha256(archive.read_bytes()).hexdigest() != SUM:
            sys.exit(f"{archive} is not the archive this was written for")
        with tarfile.open(archive) as t:
            t.extractall(OUT, filter="data")
    return root


def main():
    if len(sys.argv) < 2:
        sys.exit(__doc__)
    root, bad = fetched(), 0
    for name in sys.argv[2:] or FILES:
        print(name)
        path = OUT / f"official-{name}.lua"
        path.write_text(pieces((root / f"{name}.lua").read_text("latin1")), "latin1")
        theirs = failures(["lua5.4", str(path)])
        for line, why in failures([sys.argv[1], str(path)]).items():
            if line not in theirs and "not in this interpreter" not in why:
                known = KNOWN.get((name, line))
                bad += known is None
                print(f"  {line}: {why}" + (f" (known: {known})" if known else ""))
    sys.exit(bad != 0)


# What is known to fail, and why that is right.
KNOWN = {
    ("math", 825): "`math.random` has numbers of its own for a seed",
    ("math", 839): "the same",
    ("math", 840): "the same",
    ("sort", "invalid order function"): "a comparison that contradicts itself is not told",
    ("literals", 211): "`%p` is lacking",
    ("literals", 297): "`os.setlocale` is lacking",
    ("pm", 410): "`%p` is lacking",
}

if __name__ == "__main__":
    main()
