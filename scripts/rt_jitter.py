#!/usr/bin/env python3
"""Runs programs that hang where a scheduler loses a wake, on both native runtimes with a pause at
every lock and at every step of a nap (docs/state-machines.md R-Nap, R-Choice).

    rt_jitter.py [runs]    each program of tests/cases/native/{woken,due}.case so often (default 12) on
                           each device and runtime; exit 1 where one hangs

A pause makes a window of a few instructions one of microseconds: a lost wake that no run of the
plain runtime met hung one run in thirty here. The pauses are put into copies of src/native/rt.c and
selfhost/rt under $TMPDIR; a place that the code no longer has ends the script, naming it.

    WEIR     the compiler of the C runtime (default target/release/weir)
    SELF     the self-hosted one (default target/selfhost/weir)
"""
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
WOKEN = "tests/cases/native/woken.case"
# Case, program, arguments. The second `fan` has timers in flight, which a lost last choice needs.
PROGRAMS = [
    (WOKEN, "meet", []),
    (WOKEN, "fan", ["8", "4", "0", "100", "{seed}", "8"]),
    (WOKEN, "fan", ["8", "4", "2", "40", "{seed}", "3"]),
    (WOKEN, "hang", ["4", "100", "0", "12000", "{seed}", "3000"]),
    ("tests/cases/native/due.case", "timers", ["100"]),
]
TIMEOUT = 120

C_JITTER = """
#include <unistd.h>
static _Thread_local unsigned jit_s;
__attribute__((noinline)) static void jit(void) {
    jit_s = jit_s * 1103515245u + 12345u + (unsigned)(uintptr_t)&jit_s;
    unsigned r = jit_s >> 12;
    if (r % 64 == 0) usleep((r >> 6) % 60);
    else if (r % 4 == 0) for (volatile unsigned i = (r >> 6) % 600; i; i--) {}
}
__attribute__((noinline)) static void jit_long(void) {
    jit();
    if ((jit_s >> 7) % 16 == 0) usleep(100);
}
static int jlock(pthread_mutex_t *m) { jit(); int r = pthread_mutex_lock(m); jit(); return r; }
static int junlock(pthread_mutex_t *m) { int r = pthread_mutex_unlock(m); jit(); return r; }
#undef pthread_mutex_lock
#undef pthread_mutex_unlock
#define pthread_mutex_lock(m) jlock(m)
#define pthread_mutex_unlock(m) junlock(m)

"""

WEIR_LOCK = """pub fn lock(l: Word) with Futex {
    jitter();
    if !try_lock(l) { contended(l) };
    jitter()
}

#[inline(never)]
pub fn jitter() with Futex {
    let t = now();
    let r = (t >> 3) *% 40503;
    let n = if r & 1008 == 0 {
        r >> 10 & 65535
    } else if r & 48 == 0 {
        r >> 10 & 2047
    } else {
        0
    };
    if n != 0 { while now() < t +% n {} }
}

#[inline(never)]
pub fn jitter_long() with Futex {
    jitter();
    let t = now();
    if (t >> 5) *% 40503 & 240 == 0 { while now() < t +% 100_000 {} }
}"""


def replaced(s, old, new, where):
    if s.count(old) != 1:
        sys.exit(f"rt_jitter: {where} has {s.count(old)} of `{old.strip()[:70]}`, not 1: move the pause")
    return s.replace(old, new)


def in_fn(s, head, change, where):
    """`s` with the body of the function whose definition starts with `head` changed."""
    i = s.rfind(head)
    if i < 0:
        sys.exit(f"rt_jitter: {where} has no `{head}`: move the pause")
    j = s.index("\n}\n", i)
    body = change(s[i:j])
    if body == s[i:j]:
        sys.exit(f"rt_jitter: nothing to pause at in `{head}` of {where}")
    return s[:i] + body + s[j:]


def jitter_c(to):
    shutil.copytree(ROOT / "src/native", to)
    path = to / "rt.c"
    s = replaced(path.read_text(), "// An arena chunk's header, before its first allocation.",
                 C_JITTER + "// An arena chunk's header, before its first allocation.", "rt.c")
    step = r"(?m)^(    )((?:duty_add|choice_held|__atomic_|if \(!?__atomic|uint64_t (?:duty|open) = |return __atomic).*;)$"
    for head in ("nap_begin(", "nap_choice(", "nap_end(", "nap_claim(", "watch_end("):
        kind = "int" if head == "nap_claim(" else "void"
        s = in_fn(s, f"static {kind} {head}", lambda b: re.sub(step, r"\1jit(); \2", b), "rt.c")
    for head in ("keep_begin(", "keep_end(", "timers_told("):
        s = in_fn(s, f"static void {head}", lambda b: re.sub(r"(?m)^    (if |for |int64_t told)", r"    jit();\n    \1", b), "rt.c")
    # Now and then long enough for a whole look elsewhere: between the count and the look of the
    # last that was chosen for a shard.
    s = in_fn(s, "static void duty_end(", lambda b: re.sub(r"(?m)^    (if \(|int64_t told)", r"    jit_long();\n    \1", b), "rt.c")
    path.write_text(s)


def jitter_weir(to):
    for part in ("std", "selfhost"):
        shutil.copytree(ROOT / part, to / part)
    shutil.copy(ROOT / "Cargo.toml", to)
    rt = to / "selfhost/rt"

    def change(name, f):
        (rt / name).write_text(f((rt / name).read_text()))

    change("futex.weir", lambda s: replaced(
        s, "pub fn lock(l: Word) with Futex {\n    if !try_lock(l) { contended(l) }\n}", WEIR_LOCK, "futex.weir"))
    use = "use rt::futex::{Futex, Word, lock, unlock};"
    with_jitter = "use rt::futex::{Futex, Word, jitter, lock, unlock};"
    claim = "            let mine = if k.is_none()"

    def choices(s):
        s = replaced(s, use, "use rt::futex::{Futex, Word, jitter, jitter_long, lock, unlock};", "shard.weir")
        s = replaced(s, claim, "            jitter();\n" + claim, "shard.weir")
        # As in `duty_end` of rt.c.
        return in_fn(s, "fn spend(", lambda b: re.sub(r"(?m)^    if ", "    jitter_long();\n    if ", b), "shard.weir")

    change("shard.weir", choices)

    def naps(s):
        s = replaced(s, use, with_jitter, "sched.weir")
        for head in ("fn lie_down(", "fn get_up("):
            s = in_fn(s, head, lambda b: re.sub(
                r"(?m)^    (s\.|t\.get|naps|let last)", r"    jitter();\n    \1",
                re.sub(r"\) (-> Duty )?\{\n", lambda m: f") {m[1] or ''}with Futex {{\n", b, count=1)), "sched.weir")
        after = "            s.due = TURN\n        };\n"
        return replaced(s, after, after + "        jitter();\n", "sched.weir")

    change("sched.weir", naps)


def programs(to):
    """The cases' files, each written to `to`."""
    for case in {case for case, _, _ in PROGRAMS}:
        for part in re.split(r"^-- file ", (ROOT / case).read_text(), flags=re.M)[1:]:
            name, text = part.split("\n", 1)
            if name.endswith(".weir"):
                (to / name).write_text(text)


def build(dir):
    weir = Path(os.environ.get("WEIR") or ROOT / "target/release/weir").resolve()
    self_ = Path(os.environ.get("SELF") or ROOT / "target/selfhost/weir").resolve()
    env = {k: v for k, v in os.environ.items() if k not in ("WEIR_RT", "WEIR_DEVICE", "WEIR_CPU", "WEIR_ROOT")}
    jitter_c(dir / "native")
    jitter_weir(dir / "root")
    programs(dir)
    run = lambda args, **more: subprocess.run([str(a) for a in args], check=True, env={**env, **more})
    for name in {name for _, name, _ in PROGRAMS}:
        src, ll = dir / f"{name}.weir", dir / f"{name}.ll"
        run([weir, "build", "-O", "--emit-llvm", src, "-o", ll], WEIR_ROOT=str(ROOT))
        native = dir / "native"
        run(["clang", "-w", "-O2", f"-I{native}", "-o", dir / f"{name}.c", ll, native / "rt.c", native / "rt_dev.c",
             "-lpthread", "-lm"])
        run([self_, "build", "-O", src, "-o", dir / f"{name}.self"], WEIR_ROOT=str(dir / "root"))
    return env


def main():
    runs = int(sys.argv[1]) if len(sys.argv) > 1 else 12
    dir = Path(tempfile.mkdtemp(prefix="rt-jitter-"))
    env = build(dir)
    built = [(name, args, runtime, dir / f"{name}.{suffix}") for _, name, args in PROGRAMS
             for runtime, suffix in (("rt.c", "c"), ("selfhost/rt", "self"))]
    bad = 0
    for name, given, runtime, program in built:
        for device in ("uring", "epoll"):
            hung = 0
            for seed in range(1, runs + 1):
                args = [a.format(seed=seed) for a in given]
                try:
                    p = subprocess.run([program, *args], env={**env, "WEIR_DEVICE": device}, timeout=TIMEOUT,
                                       stdout=subprocess.DEVNULL, stderr=subprocess.PIPE)
                    if p.returncode:
                        sys.exit(f"rt_jitter: {name} on {runtime}, {device}: exit {p.returncode}: {p.stderr[-300:]!r}")
                except subprocess.TimeoutExpired:
                    hung += 1
            bad += hung
            print(f"{' '.join([name, *given])} {runtime} {device}: {hung} of {runs} hung", flush=True)
    if bad:
        sys.exit(f"rt_jitter: {bad} hung: a wake was lost (docs/debugging.md); the programs are in {dir}")
    shutil.rmtree(dir)


if __name__ == "__main__":
    main()
