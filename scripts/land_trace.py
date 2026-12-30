#!/usr/bin/env python3
"""What the test binaries open of the repository, held to what scripts/land_reads.py says they read.

  land_trace.py run <out dir> [<suite>...]   runs each test binary of `cargo test --profile gate`
                                             (or those named) under strace and writes the tracked
                                             files and the directories it opened to <out>/<suite>
  land_trace.py check <out dir>              fails for each file opened by a suite that a change
                                             of the file would not run again

`just land` keeps a suite's verdict by what the table says the suite reads, so a file missing there
lets a stale verdict stand. The table's own `check` reads the suites' text, which does not show a
path that is put together; this reads what they do. `just background` runs both on master.
"""

import json
import os
import pathlib
import re
import subprocess
import sys
import tomllib

import land_reads

ROOT = pathlib.Path(__file__).resolve().parent.parent
# `openat(AT_FDCWD, "path", …) = 7</path>`, or its end alone where another thread's call came between
# (`<... openat resumed>) = 7</path>`): -y names the file each descriptor is of.
OPENED = re.compile(r'open(?:at2?)?(?:\(| resumed>).*= \d+<([^>]*)>$')
RAN = re.compile(r'execve\("([^"]+)"')


def tracked():
    out = subprocess.run(["git", "-C", ROOT, "ls-files", "-z"], capture_output=True, check=True)
    return set(out.stdout.decode().split("\0")) - {""}


def binaries():
    """Each test binary by its name in a landing, as scripts/land_dispatch.sh names them."""
    env = {**os.environ, "RUSTC_WRAPPER": "", "CARGO_INCREMENTAL": "0"}
    out = {}
    suites = re.search(r'^selfhost_suites := "([^"]*)"', (ROOT / "justfile").read_text(), re.M)[1].split()
    for args in [], [a for s in suites for a in ("--test", s)]:
        r = subprocess.run(["cargo", "test", "-q", "--profile", "gate", *args, "--no-run", "--message-format=json"],
                           cwd=ROOT, env=env, capture_output=True, text=True, check=True)
        for line in filter(lambda l: l.startswith("{"), r.stdout.splitlines()):
            a = json.loads(line)
            if a.get("executable") and a["profile"]["test"]:
                kind, name = a["target"]["kind"][0], a["target"]["name"]
                out[{"lib": "lib", "test": name}.get(kind, f"bin-{name}")] = a["executable"]
    return out


def compiled(exe):
    """What a binary was compiled from, `include_str!`'s files among it: cargo's dep file beside it."""
    text = pathlib.Path(f"{exe}.d").read_text().split("\n")[0].split(": ", 1)[1]
    return {os.path.normpath(ROOT / p) for p in text.replace("\\ ", "\0").split()}


def run(out, names):
    out.mkdir(parents=True, exist_ok=True)
    files = tracked()
    dirs = {str(d) for f in files for d in pathlib.PurePosixPath(f).parents}
    found = binaries()
    # The library, in every one: src/ and what it embeds, std and all.
    library = set().union(*(d for d in (compiled(str(f)[:-2]) for f in ROOT.glob("target/gate/build/weir/*/out/*.d"))
                            if str(ROOT / "src/lib.rs") in d))
    # What cargo gives a test binary, .cargo/config.toml's stack among it.
    config = tomllib.loads((ROOT / ".cargo/config.toml").read_text()).get("env", {})
    given = {k: v if isinstance(v, str) else v["value"] for k, v in config.items()}
    failed = 0
    # `git diff`, which tests/native.rs runs, opens each file younger than the index.
    subprocess.run(["git", "-C", ROOT, "update-index", "-q", "--refresh", "--force-write-index"])
    for name in names or sorted(found):
        env = {k: v for k, v in os.environ.items() if not k.startswith("WEIR_")} | given
        env |= {"CARGO_MANIFEST_DIR": str(ROOT), "XDG_CACHE_HOME": str(ROOT / "target/test-cache")}
        # A tenth of the native programs open what all of them do.
        env |= {"WEIR_NATIVE_SINCE": "HEAD", "WEIR_STD_DEMAND_SINCE": "HEAD"}
        log = out / f"{name}.log"
        read = {p[len(str(ROOT)) + 1:] for p in compiled(found[name]) | library} & files
        r, w = os.pipe()
        with open(log, "wb") as said:
            child = subprocess.Popen(
                ["strace", "-f", "-y", "-qq", "--seccomp-bpf", "-e", "trace=open,openat,openat2,execve",
                 "-e", "signal=none", "-o", f"/dev/fd/{w}", found[name], *([] if name == "bin-weir" else ["-q"])],
                cwd=ROOT, env=env, stdout=said, stderr=said, pass_fds=[w],
            )
            os.close(w)
            for line in open(r, errors="replace"):
                m = OPENED.search(line.rstrip()) or RAN.search(line)
                if not m or not m[1].startswith(f"{ROOT}/"):
                    continue
                p = m[1][len(str(ROOT)) + 1:]
                if p in files:
                    read.add(p)
                elif p in dirs:
                    read.add(p + "/")
        status = child.wait()
        # One that did not run to its end opened less than it reads. A test that fails here did: a few
        # look at their own descriptors or their speed, which strace moves.
        ended = status in (0, 1, 101)
        (out / name).unlink(missing_ok=True)
        if ended:
            (out / name).write_text("".join(f"{p}\n" for p in sorted(read)))
        failed |= not ended
        print(f"land_trace: {name}: exit {status}, {len(read)} paths", flush=True)
    return failed


def check(out):
    """A file opened needs a row that runs the suite again; a directory opened is a listing, which a
    file added or taken away under it changes, so a file of it stands for it."""
    bad, compiled = {}, land_reads.embedded(ROOT)
    for f in sorted(p for p in out.iterdir() if p.suffix != ".log"):
        for p in f.read_text().split("\n"):
            if not p or p.endswith("/"):
                continue
            if not land_reads.reads_it(f.name, p, compiled):
                row = land_reads.row_of(p, land_reads.UNREAD) or land_reads.row_of(p, land_reads.READS) or p
                bad.setdefault((f.name, row), []).append(p)
    for (suite, row), files in sorted(bad.items()):
        print(f"land_trace: `{suite}` opens {len(files)} of {row} ({files[0]}); list it there in READS, or no more in UNREAD", file=sys.stderr)
    return 1 if bad else 0


def main():
    match sys.argv[1:]:
        case ["run", out, *names]:
            sys.exit(run(pathlib.Path(out).resolve(), names))
        case ["check", out]:
            sys.exit(check(pathlib.Path(out)))
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main()
