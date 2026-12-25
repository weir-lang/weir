#!/usr/bin/env python3
"""`just tree-sitter`: regenerate editors/tree-sitter-weir, run its corpus, then parse every tracked
`.weir` file and every program of docs/tutorial.md and docs/reference.md with it, failing on any
ERROR or MISSING node.

Not parsed: a file with a `//~ ERROR S-Parse` annotation, whose syntax weir rejects too, and
spikes/, snapshots the parsers do not keep current (spikes/README.md), and tests/selfhost_tool/, whose
files are to be complained of. Needs the `tree-sitter`
CLI (0.25 or later) and a C compiler.
"""

import os
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
GRAMMAR = ROOT / "editors" / "tree-sitter-weir"
# The docs whose ```weir blocks tests/examples.rs runs as whole programs.
DOCS = ["docs/tutorial.md", "docs/reference.md"]
S_PARSE = re.compile(r"^\s*//~ ERROR S-Parse\b", re.M)
BAD = re.compile(r"\((ERROR|MISSING)[^\[]*\[(\d+), (\d+)\]")


def run(args, **kw):
    """Runs `args`, exiting with its output when it fails."""
    r = subprocess.run(args, capture_output=True, text=True, **kw)
    if r.returncode != 0:
        sys.stderr.write(r.stdout + r.stderr)
        sys.exit(f"tree-sitter: `{' '.join(map(str, args))}` failed (exit {r.returncode})")
    return r.stdout


def doc_programs(out):
    """Writes each ```weir block of DOCS to `out`; returns {file written: (doc, its first line)}."""
    written = {}
    for doc in DOCS:
        lines = (ROOT / doc).read_text().split("\n")
        i = 0
        while i < len(lines):
            if lines[i].startswith("```weir"):
                j = i + 1
                while j < len(lines) and lines[j] != "```":
                    j += 1
                path = out / f"{doc.replace('/', '__')}__{i + 2}.weir"
                path.write_text("\n".join(lines[i + 1 : j]) + "\n")
                written[str(path)] = (doc, i + 2)
                i = j
            i += 1
    return written


def main():
    if shutil.which("tree-sitter") is None:
        sys.exit("tree-sitter: the `tree-sitter` CLI is not on PATH (npm i -g tree-sitter-cli)")
    tmp = pathlib.Path(tempfile.mkdtemp(prefix="weir-tree-sitter-"))
    try:
        # An empty loader config: the parser comes from --lib-path, not a parser directory.
        config = tmp / "config.json"
        config.write_text('{"parser-directories": []}\n')
        run(["tree-sitter", "generate"], cwd=GRAMMAR)
        run(["tree-sitter", "test", "-p", ".", "--config-path", config], cwd=GRAMMAR)
        lib = tmp / "weir.so"
        run(["tree-sitter", "build", "-o", lib], cwd=GRAMMAR)

        tracked = run(["git", "ls-files", "--", "*.weir", ":!spikes/", ":!tests/selfhost_tool/"], cwd=ROOT).split()
        files, skipped = [], 0
        for f in tracked:
            if S_PARSE.search((ROOT / f).read_text()):
                skipped += 1
            else:
                files.append(str(ROOT / f))
        docs_dir = tmp / "docs"
        docs_dir.mkdir()
        programs = doc_programs(docs_dir)
        paths = tmp / "paths.txt"
        paths.write_text("\n".join(files + list(programs)) + "\n")

        r = subprocess.run(
            ["tree-sitter", "parse", "--lib-path", lib, "--lang-name", "weir", "-q",
             "--config-path", config, "--paths", paths],
            capture_output=True, text=True,
        )
        failures = []
        for line in (r.stdout + r.stderr).splitlines():
            m = BAD.search(line)
            if not m:
                continue
            path = line.split("\t")[0].strip()
            row, col = int(m.group(2)), int(m.group(3)) + 1
            doc, first = programs.get(path, (os.path.relpath(path, ROOT), 1))
            failures.append(f"{doc}:{first + row}:{col}: {m.group(1)}")
        if failures or r.returncode != 0:
            sys.stderr.write("\n".join(failures) + "\n")
            sys.exit(f"tree-sitter: {len(failures)} of {len(files) + len(programs)} parses have "
                     f"ERROR or MISSING nodes (parse exit {r.returncode})")
        print(f"tree-sitter: corpus ok; {len(files)} files and {len(programs)} doc programs parse "
              f"with no ERROR or MISSING node ({skipped} S-Parse cases not parsed)")
    finally:
        shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    main()
