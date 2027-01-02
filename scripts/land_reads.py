#!/usr/bin/env python3
"""Which verdicts of an earlier landing `just land` keeps, and which suite reads what (decision 16345).

`just land` records each step and test binary that passed, with the git tree it passed on. A later
landing, or the same one begun again, keeps that verdict where its own tree differs from that one
only in paths the suite does not read: `READS` lists the readers of some, `UNREAD` who does not read
others, and a suite's `tests/<suite>.rs` is its own. Every suite reads the rest (Cargo.*, src/, std/,
tests/common/, a script, the recipe), and what src/ compiles in (`embedded`).

  land_reads.py key <dir>                        what every kept verdict rests on besides the
                                                 tree: <dir>'s recipe and scripts, the compilers
  land_reads.py keep <repo> <record> <key> <tree>   of the lines `<id>\t<what>` on stdin, prints
                                                 `<id> <tree it passed on>` for each one kept
  land_reads.py put <record> <key> <tree> <id> <what> <status>   records a verdict; a failure
                                                 (a nonzero status) forgets the last one
  land_reads.py ids <record>                     the ids recorded
  land_reads.py check [<dir>]                    fails when a suite names a path of `READS` its
                                                 row does not list it for
"""

import hashlib
import os
import pathlib
import re
import subprocess
import sys

# A path, or a directory's paths, and the test binaries (cargo's names; `lib` is src/'s own tests)
# that read it. A path is listed only while few suites read it: a changed one reruns its row.
READS = {
    # A blessing writes it into the merge (scripts/land_generated.py).
    "docs/corpus.md": "bless cli selfhost_fmt selfhost_tool std_base",
    "tests/cases/": "cases selfhost_tool",
    "tests/cli/": "bless cases cli fmt fmt_widths lsp selfhost_fmt selfhost_lines selfhost_native selfhost_tool surface",
    "tests/cli.rs": "",
    "tests/examples-extra/": "examples fmt fmt_widths generate metamorphic mutate native por roundtrip"
    " selfhost_check selfhost_elab selfhost_fmt selfhost_native steps",
    "tests/fmt/": "fmt fmt_widths selfhost_fmt",
    "tests/generator/": "generate metamorphic mutate native selfhost_native",
    "tests/incremental/": "incremental_sweep",
    "tests/lsp-sessions/": "lsp selfhost_tool",
    "tests/mutator/": "generate mutate",
    "tests/native/": "cases cli fmt fmt_widths macos native selfhost_fmt selfhost_native selfhost_tool",
    "tests/readme/": "cases examples fmt fmt_widths macos selfhost_fmt selfhost_tool",
    "tests/rt_dev/": "rt_dev",
    "tests/rust-oracle/": "cases cli fmt fmt_widths rust_oracle selfhost_fmt selfhost_native",
    "tests/selfhost_check/": "selfhost_check selfhost_native",
    "tests/selfhost_elab/": "fmt fmt_widths selfhost_elab selfhost_fmt selfhost_native",
    "tests/selfhost_native/": "fmt fmt_widths selfhost_fmt selfhost_native selfhost_x86",
    "tests/selfhost_tool.d/": "selfhost_lines selfhost_tool",
    "tests/taste/": "examples fmt fmt_widths native selfhost_fmt",
    "tests/unicode/": "unicode",
}
# A path, or a directory's paths, and who does not read it: each suite and step not named does.
# As scripts/land_trace.py saw them run (decision 17066), `just land-reads` again on master; a step
# as its recipe says. The first row that holds a path speaks for it, before `READS`.
UNREAD = {
    "selfhost/run.known": "bin-weir cases cli copies corpus examples explain fixes floats fmt generate incremental lib lsp "
    "macos metamorphic native roundtrip rt_dev rust_oracle selfhost selfhost_check selfhost_elab "
    "selfhost_fmt selfhost_native selfhost_programs selfhost_lines selfhost_rt selfhost_tool selfhost_wasm "
    "selfhost_x86 std std_demand surface trace unicode bless stable mats mdiff mmd model play",
    "selfhost/roundtrip.known": "bin-weir cases cli copies corpus examples explain fixes floats fmt generate incremental lib lsp "
    "macos metamorphic native roundtrip rt_dev rust_oracle selfhost_check selfhost_elab selfhost_fmt "
    "selfhost_native selfhost_programs selfhost_lines selfhost_rt selfhost_run selfhost_tool selfhost_wasm "
    "selfhost_x86 std std_demand surface trace unicode bless stable mats mdiff mmd model play",
    "selfhost/mutants/": "bin-weir cli copies corpus examples explain fixes floats generate incremental lib lsp macos "
    "metamorphic rt_dev rust_oracle std std_demand surface trace unicode stable mats mdiff mmd model "
    "play",
    "selfhost/": "bin-weir cli copies corpus examples explain fixes floats generate incremental lib lsp macos "
    "metamorphic rt_dev rust_oracle std std_demand surface trace unicode stable mats mdiff mmd model",
    "tests/corpus/": "bin-weir copies examples floats fmt generate incremental rt_dev rust_oracle selfhost_elab "
    "selfhost_fmt selfhost_programs selfhost_wasm selfhost_x86 std std_demand unicode stable mats mmd "
    "model play",
    "tests/surface/": "bin-weir copies corpus explain floats generate macos rt_dev rust_oracle selfhost "
    "selfhost_programs selfhost_rt selfhost_run selfhost_x86 std trace unicode stable mats mmd model "
    "play",
    "tests/std/": "bin-weir cli copies corpus explain fixes generate incremental lib macos metamorphic rt_dev "
    "rust_oracle selfhost selfhost_elab selfhost_programs selfhost_rt selfhost_run selfhost_x86 "
    "surface trace stable mats mdiff mmd model play",
    "tests/matrices/": "bin-weir cases cli copies corpus examples explain fixes floats fmt generate incremental lib lsp "
    "macos metamorphic native roundtrip rt_dev rust_oracle selfhost selfhost_check selfhost_elab "
    "selfhost_fmt selfhost_native selfhost_programs selfhost_lines selfhost_rt selfhost_run selfhost_tool "
    "selfhost_wasm selfhost_x86 std std_demand surface trace unicode bless stable mdiff model play",
    "examples/": "bin-weir cli corpus explain fixes floats generate rt_dev rust_oracle selfhost_programs "
    "selfhost_run selfhost_wasm selfhost_x86 std surface trace unicode bless stable mats mdiff mmd "
    "model play",
    "wgrep/": "bin-weir cli copies corpus explain fixes floats generate incremental lib lsp macos metamorphic "
    "native rt_dev rust_oracle selfhost_check selfhost_elab selfhost_native selfhost_programs "
    "selfhost_lines selfhost_rt selfhost_run selfhost_wasm selfhost_x86 std std_demand surface trace unicode stable "
    "mats mdiff mmd model play",
    "bench/": "bin-weir cases cli copies corpus explain fixes floats generate incremental lib lsp "
    "macos metamorphic roundtrip rt_dev rust_oracle selfhost selfhost_check selfhost_elab "
    "selfhost_native selfhost_programs selfhost_lines selfhost_rt selfhost_run selfhost_tool selfhost_wasm "
    "selfhost_x86 std std_demand surface trace unicode bless stable mats mdiff mmd model play",
    "docs/": "bin-weir cases cli copies corpus explain fixes floats generate incremental lib lsp macos "
    "metamorphic rt_dev rust_oracle selfhost selfhost_check selfhost_elab selfhost_fmt "
    "selfhost_native selfhost_programs selfhost_lines selfhost_rt selfhost_run selfhost_tool selfhost_wasm "
    "selfhost_x86 std std_demand surface trace unicode stable mats mdiff mmd model play",
    "model/": "bin-weir cases cli copies corpus examples explain fixes floats fmt generate incremental lib lsp "
    "macos metamorphic native roundtrip rt_dev rust_oracle selfhost selfhost_check selfhost_elab "
    "selfhost_fmt selfhost_native selfhost_programs selfhost_lines selfhost_rt selfhost_run selfhost_tool "
    "selfhost_wasm selfhost_x86 std std_demand surface trace unicode bless stable mats play",
    "editors/": "bin-weir cases cli copies corpus examples explain fixes floats generate incremental lib macos "
    "metamorphic native roundtrip rt_dev rust_oracle selfhost selfhost_check selfhost_elab "
    "selfhost_fmt selfhost_native selfhost_programs selfhost_lines selfhost_rt selfhost_run selfhost_tool "
    "selfhost_wasm selfhost_x86 std std_demand surface trace unicode bless stable mats mdiff mmd "
    "model play",
    "playground/": "bin-weir cases cli copies corpus explain fixes floats generate incremental lib lsp macos rt_dev "
    "rust_oracle selfhost selfhost_native selfhost_programs selfhost_lines selfhost_rt selfhost_run selfhost_tool "
    "selfhost_x86 std std_demand surface trace unicode bless stable mats mdiff mmd model",
    "skills/": "bin-weir cases copies corpus examples explain fixes floats generate incremental lib lsp macos "
    "metamorphic native roundtrip rt_dev rust_oracle selfhost selfhost_check selfhost_elab "
    "selfhost_fmt selfhost_native selfhost_programs selfhost_lines selfhost_rt selfhost_run selfhost_tool "
    "selfhost_wasm selfhost_x86 std std_demand surface trace unicode bless stable mats mdiff mmd "
    "model play",
    "fuzz/": "bin-weir cases cli copies corpus examples explain fixes floats fmt generate incremental lib lsp "
    "macos metamorphic native roundtrip rt_dev rust_oracle selfhost selfhost_check selfhost_elab "
    "selfhost_fmt selfhost_native selfhost_programs selfhost_lines selfhost_rt selfhost_run selfhost_tool "
    "selfhost_wasm selfhost_x86 std std_demand surface trace unicode bless stable mats mdiff mmd "
    "model play",
    "mutants/": "bin-weir cases cli copies corpus examples explain fixes floats fmt generate incremental lib lsp "
    "macos metamorphic native roundtrip rt_dev rust_oracle selfhost selfhost_check selfhost_elab "
    "selfhost_fmt selfhost_native selfhost_programs selfhost_lines selfhost_rt selfhost_run selfhost_tool "
    "selfhost_wasm selfhost_x86 std std_demand surface trace unicode bless stable mats mdiff mmd "
    "model play",
    ".github/": "bin-weir cases cli copies corpus examples explain fixes floats fmt generate incremental lib lsp "
    "macos metamorphic native roundtrip rt_dev rust_oracle selfhost selfhost_check selfhost_elab "
    "selfhost_fmt selfhost_native selfhost_programs selfhost_lines selfhost_rt selfhost_run selfhost_tool "
    "selfhost_wasm selfhost_x86 std std_demand surface trace unicode bless stable mats mdiff mmd "
    "model play",
    "README.md": "bin-weir cases cli copies corpus explain fixes floats fmt generate incremental lib lsp macos "
    "metamorphic roundtrip rt_dev rust_oracle selfhost selfhost_check selfhost_elab selfhost_fmt "
    "selfhost_native selfhost_programs selfhost_lines selfhost_rt selfhost_run selfhost_tool selfhost_wasm "
    "selfhost_x86 std std_demand surface trace unicode bless stable mats mdiff mmd model play",
    "CHANGELOG.md": "bin-weir cases cli copies corpus examples explain fixes floats fmt generate incremental lib lsp "
    "macos metamorphic native roundtrip rt_dev rust_oracle selfhost selfhost_check selfhost_elab "
    "selfhost_fmt selfhost_native selfhost_programs selfhost_lines selfhost_rt selfhost_run selfhost_tool "
    "selfhost_wasm selfhost_x86 std std_demand surface trace unicode bless stable mats mdiff mmd "
    "model play",
    "CONTRIBUTING.md": "bin-weir cases cli copies corpus examples explain fixes floats fmt generate incremental lib lsp "
    "macos metamorphic native roundtrip rt_dev rust_oracle selfhost selfhost_check selfhost_elab "
    "selfhost_fmt selfhost_native selfhost_programs selfhost_lines selfhost_rt selfhost_run selfhost_tool "
    "selfhost_wasm selfhost_x86 std std_demand surface trace unicode bless stable mats mdiff mmd "
    "model play",
}
# Every landing runs it, in the blessing and as a test binary: it reads all of tests/ for its rules.
ALWAYS = {"spec"}
# Functions of tests/common/ that read paths of `READS` for the suite calling them: the files each
# reads.
HELPERS = {
    "as_they_say": "tests/cases/*",
    "example_files": "tests/examples-extra/*",
    "surface_example_files": "tests/examples-extra/*",
    "repository_files": "tests/**/*.weir",
}
# What a landing's other kept steps run, which read no path of `READS`.
STEPS = ["model/*.sh", "scripts/matrices.py"]

STRING = re.compile(r'"((?:[^"\\\n]|\\.)*)"')
COMMENT = re.compile(r"^\s*(?://|#(?!\[|!\[)).*$", re.M)
MOD = re.compile(r'(?:#\[path = "([^"]+)"\]\s*(?:#\[[^\]]*\]\s*)*)?(?:pub(?:\([a-z]+\))? )?mod (\w+);')


def key(root):
    """What runs a suite, the recipes and the dispatcher of the checkout at `root`, and the
    compilers, as one hash. This table is none of it: a landing judges an old verdict by the new one."""
    h = hashlib.sha256()
    for f in root / "justfile", root / "scripts/land_dispatch.sh":
        if f.is_file():
            h.update(f.name.encode() + b"\0" + f.read_bytes() + b"\0")
    for cmd in (["rustc", "-V"], [os.environ.get("WEIR_CLANG", "clang"), "--version"]):
        try:
            h.update(subprocess.run(cmd, capture_output=True).stdout + b"\0")
        except OSError:
            h.update(b"none\0")
    return h.hexdigest()


def embedded(root):
    """The files outside src/ that src/ compiles into the library, std's aside, which no row names."""
    found = set()
    for f in pathlib.Path(root, "src").rglob("*.rs"):
        for p in re.findall(r'include_(?:str|bytes)!\(\s*"([^"]+)"', f.read_text()):
            found.add(os.path.relpath(os.path.normpath(f.parent / p), root))
    return found


def row_of(path, table):
    """The first row of `table` that holds `path`."""
    return next((k for k in table if path == k or k.endswith("/") and path.startswith(k)), None)


def reads_it(name, path, compiled=frozenset()):
    """Whether a change of `path` can move the verdict of suite or step `name`."""
    if name in ALWAYS or path in compiled:
        return True
    own = re.fullmatch(r"tests/(\w+)\.rs", path)
    unread, row = row_of(path, UNREAD), row_of(path, READS)
    if unread:
        return name not in UNREAD[unread].split()
    if row or own:
        return name in {own and own[1], *READS.get(row, "").split()}
    return True


def read_record(path):
    try:
        lines = pathlib.Path(path).read_text().splitlines()
    except OSError:
        return {}
    return {f[0]: f[1:] for f in (l.split("\t") for l in lines) if len(f) == 4}


def keep(repo, record, now_key, tree, wanted):
    passed, moved, compiled = read_record(record), {}, embedded(repo)
    for line in wanted:
        id, _, what = line.rstrip("\n").partition("\t")
        name = id.removeprefix("t:")
        if name in ALWAYS or id not in passed or passed[id][:2] != [what, now_key]:
            continue
        was = passed[id][2]
        if was not in moved:
            r = subprocess.run(
                ["git", "-C", repo, "diff", "--name-only", "--no-renames", "-z", was, tree],
                capture_output=True, text=True,
            )
            # A tree git no longer holds keeps nothing.
            moved[was] = [p for p in r.stdout.split("\0") if p] if r.returncode == 0 else None
        if moved[was] is not None and not any(reads_it(name, p, compiled) for p in moved[was]):
            print(id, was)


def put(record, now_key, tree, id, what, status):
    passed = read_record(record)
    passed.pop(id, None)
    if status == "0":
        passed[id] = [what, now_key, tree]
    new = pathlib.Path(f"{record}.new")
    new.write_text("".join("\t".join([k, *v]) + "\n" for k, v in passed.items()))
    new.replace(record)


def sources(root, start):
    """`start` and the module files it declares, tests/common/ aside, and the scripts it runs."""
    todo, seen = [start], []
    while todo:
        f = todo.pop()
        if f in seen or not f.is_file():
            continue
        seen.append(f)
        text = COMMENT.sub("", f.read_text())
        for path, name in MOD.findall(text) if f.suffix == ".rs" else []:
            if path:
                todo.append(pathlib.Path(os.path.normpath(f.parent / path)))
            elif name != "common":
                near = [f.parent, f.parent / f.stem]
                todo += [d / t for d in near for t in (f"{name}.rs", f"{name}/mod.rs")]
        todo += [root / s for s in STRING.findall(text) if re.fullmatch(r"scripts/\w+\.(py|sh)", s)]
    return seen


def reads(root, pattern):
    """The rows of `READS` holding a file that matches `pattern`."""
    files = [f.relative_to(root).as_posix() for f in root.glob(pattern) if f.is_file()]
    return {k for k in READS if any(f == k or k.endswith("/") and f.startswith(k) for f in files)}


def named(root, file):
    """The rows of `READS` the text of `file` names a path of, by a string literal: written from
    the root, or beside the file as `include_str!` and a directory joined to it write one."""
    text = COMMENT.sub("", file.read_text())
    # Python's join is one path, and a prefix the shell strips off a path is none.
    text = re.sub(r'"tests"\s*/\s*"', '"tests/', re.sub(r'\$\{\w+#"[^"]*"\}', "", text))
    rows = set()
    for s in STRING.findall(text):
        s = s[s.find("tests/"):] if "tests/" in s and not s.startswith("../") else s
        beside = os.path.relpath(os.path.normpath(file.parent / s), root) if "/" in s and " " not in s else s
        for p in {s, beside}:
            p = p.rstrip("/")
            for k in READS:
                if p == "tests" or p and (p == k.rstrip("/") or p.startswith(k) or k.startswith(p + "/")):
                    rows.add(k)
    return rows


def check(root):
    """Each suite named by a file that reads a path of `READS` its row does not list it for."""
    bad = []
    suites = {f.stem: sources(root, f) for f in sorted((root / "tests").glob("*.rs"))}
    helpers = {fn: reads(root, pattern) for fn, pattern in HELPERS.items()}
    suites["lib"] = sorted((root / "src").rglob("*.rs"))
    for suite, files in suites.items():
        for f in files:
            text = COMMENT.sub("", f.read_text())
            rows = {k: "names a path of it" for k in named(root, f)}
            for fn, files_read in helpers.items():
                if re.search(rf"\b{fn}\(", text):
                    rows |= {k: f"calls {fn}" for k in files_read}
            for k, why in sorted(rows.items()):
                if suite not in ALWAYS | set(READS[k].split()) and k != f"tests/{suite}.rs":
                    bad.append(f"{k}: {f.relative_to(root)} {why}; list `{suite}` in its row")
    # tests/common/ is every suite's: a path it reads is listed through the function that does.
    for f in sorted((root / "tests/common").glob("*.rs")):
        for k in named(root, f) - {p.rstrip("*") for p in HELPERS.values()}:
            bad.append(f"{k}: {f.relative_to(root)} names a path of it; name the function in HELPERS")
    for pattern in STEPS:
        for f in sorted(root.glob(pattern)):
            for k in named(root, f):
                bad.append(f"{k}: {f.relative_to(root)}, a step's, names a path of it; drop the row")
    for k in [*READS, *UNREAD]:
        if (root / "Cargo.toml").exists() and not (root / k).exists():
            bad.append(f"{k}: no such path; drop the row")
    for b in sorted(set(bad)):
        print(f"land_reads: {b}", file=sys.stderr)
    return 1 if bad else 0


def main():
    match sys.argv[1:]:
        case ["key", root]:
            print(key(pathlib.Path(root)))
        case ["keep", repo, record, now_key, tree]:
            keep(repo, record, now_key, tree, sys.stdin)
        case ["put", record, now_key, tree, id, what, status]:
            put(record, now_key, tree, id, what, status)
        case ["ids", record]:
            print("\n".join(read_record(record)))
        case ["check", *root]:
            here = pathlib.Path(__file__).resolve().parent.parent
            sys.exit(check(pathlib.Path(*root).resolve() if root else here))
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main()
