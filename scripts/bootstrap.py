#!/usr/bin/env python3
"""The toolchain written in Weir makes itself (docs/selfhosting.md): `just bootstrap [word…]`.

    just bootstrap                  the last weir it made, or one of a release that is put there, makes
                                    weir1; weir1 makes weir2, and weir2 makes weir3. Where that one is too
                                    old to make weir1, it goes on as `rust` does
    just bootstrap from=<weir>      weir1 by that earlier self-hosted weir, or it fails
    just bootstrap rust             weir1 with no earlier one, which is also what it does where there is
                                    none: the Rust weir and clang make selfhost/asm.weir, which makes
                                    itself and weir1 (rust=<weir>: by that Rust weir)
    just bootstrap diverse          also a first weir by the Rust weir and clang alone, llvm1, whose llvm2
                                    must be that weir2
    just bootstrap unchecked        leaves out weir2's check of its own source
    just bootstrap plain            builds without -O, so that the optimiser is no part of a difference
    just bootstrap lines            builds with -g, so that a difference has its line in the source
    just bootstrap diff <a> <b>     the first function in which two programs differ, by name

It exits 0 when weir2 and weir3 are the same file and weir2 accepts the source it is made from, 1
when two that must be the same file differ, 3 when they do not and weir2 refuses the source, 2 when a
step fails. The result with all that it reads in it, one file, is target/selfhost/weir (scripts/seed.sh
does the same with no Python). The rest is in target/bootstrap (`out=<dir>` for another): a copy of std/
and selfhost/, which every step reads, and the programs.

After what the Rust weir makes, a step's PATH is one directory of programs that write down who called them and
fail: clang, cc, ld and the like. The copy has no C in it, and the programs must need no loader. A step
builds with `--unchecked`, since the source is one: weir2 checks it once, after the builds.

weir2 makes weir3 on fewer cpus than weir2 was made on: what a program is made into depends on neither the
compiler that made it nor how many threads that had.
"""

import bisect
import collections
import concurrent.futures
import difflib
import functools
import hashlib
import os
import re
import shutil
import struct
import subprocess
import sys
import time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
MAIN = "selfhost/weir.weir"
# The last weir made here, or one of a release: the next one is made by it.
OURS = os.path.join(ROOT, "target/selfhost/weir")

# What a toolchain reaches for when it cannot do the work itself.
C_TOOLS = """ar as c++ c89 c99 cc clang clang++ clang-23 cpp g++ gcc gold ld ld.bfd ld.gold ld.lld
ld64.lld lld llc llvm-ar llvm-as llvm-link mold opt ranlib tcc wasm-ld zig""".split()


class Failed(Exception):
    """A step that made nothing: what it said."""


# Programs, and where two of them differ


class Elf:
    """An x86-64 program: its sections, and its functions in the order of their addresses."""

    def __init__(self, path):
        self.path = path
        with open(path, "rb") as f:
            self.bytes = b = f.read()
        if b[:5] != b"\x7fELF\x02":
            raise Failed(f"{path} is no 64-bit ELF file")
        headers, count = struct.unpack_from("<Q", b, 32)[0], struct.unpack_from("<H", b, 56)[0]
        kinds = {struct.unpack_from("<I", b, headers + 56 * k)[0] for k in range(count)}
        # PT_INTERP: one that moves itself has PT_DYNAMIC too.
        self.static = 3 not in kinds
        at, (size, n, names) = struct.unpack_from("<Q", b, 40)[0], struct.unpack_from("<HHH", b, 58)
        rows = [struct.unpack_from("<IIQQQQII", b, at + size * k) for k in range(n)]
        strings = rows[names][4] if rows else 0
        # Name, kind, address, offset, size, link.
        self.sections = [(self.text(strings + r[0]), r[1], r[3], r[4], r[5], r[6]) for r in rows]
        self.functions, self.data = [], []
        for _, kind, _, off, size, link in self.sections:
            if kind != 2:
                continue
            strings = self.sections[link][3]
            for k in range(off, off + size, 24):
                name, info, _, _, value, long = struct.unpack_from("<IBBHQQ", b, k)
                to = {1: self.data, 2: self.functions}.get(info & 15)
                if to is not None:
                    to.append((value, long, self.text(strings + name)))
        self.functions.sort()
        self.data.sort()
        # Where what follows the functions starts: the steps to a library's, which no section holds,
        # are before it.
        last = self.functions[-1][0] if self.functions else 0
        self.end = min((s[2] for s in self.sections if s[2] > last), default=0)

    def text(self, at):
        return self.bytes[at : self.bytes.index(0, at)].decode("utf-8", "replace")

    def loaded(self, address, size):
        """The `size` bytes at `address`, fewer where the file has none."""
        for _, kind, start, off, long, _ in self.sections:
            if start and kind != 8 and start <= address < start + long:
                at = off + address - start
                return self.bytes[at : at + min(size, start + long - address)]
        return b""

    def place(self, address):
        """What `address` is in, a function, data with a name or a section, and how far into it."""
        for what, rows in (("function", self.functions), ("data", self.data)):
            k = bisect.bisect_right(rows, (address, float("inf"))) - 1
            if k < 0:
                continue
            start, long, _ = rows[k]
            if address < (self.end if what == "function" else start + max(long, 1)):
                return (what, k, address - start)
        for name, _, start, _, long, _ in self.sections:
            if start and start <= address <= start + long:
                return ("section", name, address - start)
        return None


def aligned(x, y):
    """Which place in the list `y` each place in `x` stands for, what neither shares left out."""
    short = min(len(x), len(y))
    head = next((k for k in range(short) if x[k] != y[k]), short)
    tail = next((k for k in range(short - head) if x[-1 - k] != y[-1 - k]), short - head)
    of = {k: k for k in range(head)}
    of.update({len(x) - 1 - k: len(y) - 1 - k for k in range(tail)})
    x, y = x[head : len(x) - tail], y[head : len(y) - tail]
    if len(x) + len(y) < 4000:
        for i, j, n in difflib.SequenceMatcher(None, x, y, False).get_matching_blocks():
            of.update({head + i + k: head + j + k for k in range(n)})
        return of
    # The first of a name for the first, the second for the second.
    rows = collections.defaultdict(list)
    for k, name in enumerate(y):
        rows[name].append(head + k)
    nth = collections.Counter()
    for k, name in enumerate(x):
        if nth[name] < len(rows[name]):
            of[head + k] = rows[name][nth[name]]
        nth[name] += 1
    return of


class Pair:
    """Two programs, and which function and which data of the one is which of the other."""

    def __init__(self, a, b):
        self.a, self.b = a, b
        self.of = aligned(*([f[2] for f in e.functions] for e in (a, b)))
        # Much data has one name: what it holds tells it from the rest, where no address is in it.
        self.data = aligned(*([(d[2], e.loaded(d[0], d[1])) for d in e.data] for e in (a, b)))

    def same(self, x, y):
        """Whether address `x` of the one and `y` of the other are one place, moved or not."""
        p, q = self.a.place(x), self.b.place(y)
        if p is None or q is None or p[0] != q[0]:
            return False
        if p[0] == "function":
            return self.of.get(p[1]) == q[1] and p[2] == q[2]
        if p[0] == "data":
            d, e = self.a.data[p[1]], self.b.data[q[1]]
            return p[2] == q[2] and (self.data.get(p[1]) == q[1] or d[1:] == e[1:])
        # Data that something put before it has moved.
        return p[1] == q[1] and (p[2] == q[2] or self.a.loaded(x, 32) == self.b.loaded(y, 32))


def moved(both, at_a, at_b, code_a, code_b, k):
    """The end of the address field that byte `k` of two functions is in, when both name the same
    place: a distance from the next instruction, or the address itself."""
    # The low byte of an address is the one that most often differs.
    for start in range(k, max(0, k - 7) - 1, -1):
        for size, form in ((4, "<i"), (8, "<Q")):
            if not k < start + size <= min(len(code_a), len(code_b)):
                continue
            u, v = (struct.unpack_from(form, c, start)[0] for c in (code_a, code_b))
            if both.same(u, v):
                return start + size
            # An immediate operand may stand between the field and the next instruction.
            for past in (0, 1, 2, 4) if size == 4 else ():
                end = start + 4 + past
                if both.same(at_a + end + u, at_b + end + v):
                    return start + size
    return None


def differing(both, f, g):
    """Where function `f` of the one and `g` of the other first differ in more than where things are."""
    code_a, code_b = both.a.loaded(f[0], f[1]), both.b.loaded(g[0], g[1])
    if code_a == code_b:
        return None
    k, end = 0, min(len(code_a), len(code_b))
    while k < end:
        if code_a[k : k + 64] == code_b[k : k + 64]:
            k += 64
        elif code_a[k] == code_b[k]:
            k += 1
        elif to := moved(both, f[0], g[0], code_a, code_b, k):
            k = to
        else:
            return k
    return end if len(code_a) != len(code_b) else None


def disassembled(elf, f, around):
    """The instructions of `f` near its byte `around`, where objdump is to be had."""
    if not shutil.which("objdump"):
        return []
    span = [f"--start-address={f[0]}", f"--stop-address={f[0] + f[1]}"]
    r = subprocess.run(
        ["objdump", "-d", "--no-show-raw-insn", *span, elf.path], capture_output=True, text=True
    )
    rows = [m for m in (re.match(r"\s*([0-9a-f]+):\s+(.*)", l) for l in r.stdout.splitlines()) if m]
    here = [k for k, m in enumerate(rows) if int(m[1], 16) - f[0] <= around]
    first = max(0, (here[-1] if here else 0) - 2)
    return [f"+{int(m[1], 16) - f[0]:#x}  {' '.join(m[2].split())}" for m in rows[first : first + 6]]


def line_of(elf, f, at):
    """`file:line` of byte `at` of `f`, for a program made with `-g`."""
    if not any(s[0] == ".debug_line" for s in elf.sections) or not shutil.which("addr2line"):
        return ""
    r = subprocess.run(["addr2line", "-e", elf.path, hex(f[0] + at)], capture_output=True, text=True)
    return "" if r.stdout.startswith("??") else " at " + r.stdout.strip()


def user_of(elf, k):
    """The first function whose code names function `k`, by a call or for its address: what tells a
    closure or a type's glue from the thousands of the same name."""
    to = elf.functions[k][0]
    start = elf.functions[0][0]
    code = elf.loaded(start, elf.end - start)
    for m in re.finditer(rb"\xe8|\x8d[\x05\x0d\x15\x1d\x25\x2d\x35\x3d]", code):
        at = m.end()
        if start + at + 4 + int.from_bytes(code[at : at + 4], "little", signed=True) == to:
            by = bisect.bisect_right(elf.functions, (start + at, float("inf"))) - 1
            return f", used by {told(elf.functions, by)}"
    return ""


def told(functions, k):
    """The function's name, with which of that name it is: an instance has no name of its own."""
    name = functions[k][2]
    before = sum(f[2] == name for f in functions[:k])
    whole = before + sum(f[2] == name for f in functions[k:])
    return f"`{name}`" + (f" ({before + 1} of the {whole} of that name)" if whole > 1 else "")


def compared(a, b):
    """What differs between two programs, in lines: the first function that does by its name."""
    out = [f"{a.path}: {len(a.functions):,} functions, {b.path}: {len(b.functions):,}"]
    both = Pair(a, b)
    alone_a = [k for k in range(len(a.functions)) if k not in both.of]
    alone_b = sorted(set(range(len(b.functions))) - set(both.of.values()))
    for e, alone in ((a, alone_a), (b, alone_b)):
        if alone:
            some = ", ".join(told(e.functions, k) for k in alone[:5])
            out.append(f"only in {e.path}: {len(alone):,}, the first {some}")
    first = None
    for k, to in sorted(both.of.items()):
        f, g = a.functions[k], b.functions[to]
        at = differing(both, f, g)
        if at is None:
            continue
        first = k
        out.append(f"first difference: function {k + 1:,}, {told(a.functions, k)}{user_of(a, k)}")
        for e, h in ((a, f), (b, g)):
            out.append(f"  {e.path}: {h[1]:,} bytes, differs from byte {at:#x}{line_of(e, h, at)}")
            out += ["    " + l for l in disassembled(e, h, at)]
        break
    sizes = sum(a.functions[k][1] != b.functions[to][1] for k, to in both.of.items())
    if sizes:
        out.append(f"{sizes:,} functions differ in size")
    if first is None and not alone_a and not alone_b:
        out += data_differing(a, b)
    return out


def data_differing(a, b):
    """The first difference outside the functions, which are the same."""
    for s, t in zip(a.sections, b.sections):
        x, y = (e.bytes[r[3] : r[3] + r[4]] if r[1] != 8 else b"" for e, r in ((a, s), (b, t)))
        if s[0] == t[0] and s[4] == t[4] and x == y:
            continue
        at = next((k for k, (u, v) in enumerate(zip(x, y)) if u != v), min(len(x), len(y)))
        inside = [d for d in a.data if d[0] <= s[2] + at < d[0] + d[1]] if s[2] else []
        what = f", in `{inside[0][2]}`" if inside else ""
        return [
            "every function is the same but for where things are",
            f"first difference: `{s[0]}`, {s[4]:,} and {t[4]:,} bytes, from byte {at:#x}{what}",
            f"  {a.path}: {x[at:at + 24]!r}",
            f"  {b.path}: {y[at:at + 24]!r}",
        ]
    return ["the same but for what is in no section"]


# The steps


class Bootstrap:
    def __init__(self, out):
        self.out = os.path.abspath(out)
        self.tree = os.path.join(self.out, "tree")
        self.asked = os.path.join(self.out, "asked")
        self.flags = ["--unchecked", "-O"]
        shutil.rmtree(self.out, ignore_errors=True)
        for d in ("tree", "path", "home", "cache", "tmp"):
            os.makedirs(os.path.join(self.out, d))
        for d in ("std", "selfhost"):
            shutil.copytree(os.path.join(ROOT, d), os.path.join(self.tree, d))
        for name in C_TOOLS:
            at = os.path.join(self.out, "path", name)
            with open(at, "w") as f:
                f.write(f'#!/bin/sh\necho "{name} $*" >> "{self.asked}"\nexit 127\n')
            os.chmod(at, 0o755)
        # Nothing of the caller's: no WEIR_ variable, no cache of an earlier run.
        self.alone = {
            "PATH": os.path.join(self.out, "path"),
            "HOME": os.path.join(self.out, "home"),
            "XDG_CACHE_HOME": os.path.join(self.out, "cache"),
            "TMPDIR": os.path.join(self.out, "tmp"),
            "WEIR_ROOT": self.tree,
            # What clang would make depends on which there is, and it is no part of this.
            "WEIR_BACKEND": "own",
        }
        self.with_c = {**os.environ, **{k: v for k, v in self.alone.items() if k != "PATH"}}

    def at(self, name):
        return os.path.join(self.out, name)

    def shown(self, path):
        return os.path.relpath(path, os.getcwd()) if path.startswith(self.out) else path

    def ran(self, what, cmd, env, ok=(0,), cpus=None):
        """Runs `cmd` in the copy, on `cpus` alone where given, and answers its status, what it said and
        what it cost."""
        start = time.monotonic()
        with open(self.at(re.sub(r"\W+", "-", what) + ".said"), "w+b") as said:
            # A process starts with the cpus of the thread that starts it, which are that thread's own.
            all_cpus = os.sched_getaffinity(0)
            os.sched_setaffinity(0, cpus or all_cpus)
            try:
                p = subprocess.Popen(
                    cmd, cwd=self.tree, env=env, stdin=subprocess.DEVNULL, stdout=said, stderr=said
                )
            finally:
                os.sched_setaffinity(0, all_cpus)
            _, status, use = os.wait4(p.pid, 0)
            p.returncode = os.waitstatus_to_exitcode(status)
            wall = time.monotonic() - start
            said.seek(0)
            text = said.read().decode("utf-8", "replace")
        if os.path.exists(self.asked):
            with open(self.asked) as f:
                raise Failed(f"{what}: it reached for a C toolchain: {f.readline().strip()}")
        if p.returncode not in ok:
            how = f"signal {-p.returncode}" if p.returncode < 0 else f"status {p.returncode}"
            raise Failed(f"{what}: {how}\n" + "\n".join(text.splitlines()[-20:]))
        cost = f"{wall:7.1f} s {use.ru_utime + use.ru_stime:8.1f} CPU-s {use.ru_maxrss >> 10:7,} MiB"
        return p.returncode, text, cost

    def made(self, name, by, cmd, env, cpus=None):
        """One step: the program it makes, which must be there."""
        to = self.at(name)
        _, _, cost = self.ran(name, [*cmd, "-o", to], env, cpus=cpus)
        with open(to, "rb") as f:
            hash = hashlib.sha256(f.read()).hexdigest()[:16]
        print(f"{name:<8} by {by:<26} {cost} {os.path.getsize(to):>13,} bytes  {hash}")
        return to

    def next(self, name, by, cpus=None):
        """What the self-hosted weir `by` makes of its source with nothing but itself."""
        to = self.made(name, os.path.basename(by), [by, "build", *self.flags, MAIN], self.alone, cpus)
        if not Elf(to).static:
            raise Failed(f"{name} needs a loader and C's shared libraries")
        return to

    def first(self, by):
        """weir1 by an earlier weir: with the std and the runtime that it carries, which it is known to
        work with, and where the source asks for what they have not, with the tree's. One from before the
        runtime was cut as the tree's is may link C's libraries into it: weir2 and weir3 may not."""
        own = {k: v for k, v in self.alone.items() if k != "WEIR_ROOT"}
        try:
            return self.made("weir1", os.path.basename(by), [by, "build", *self.flags, MAIN], own)
        except Failed as why:
            said = re.search(r"error\[.*", str(why))
            said = said.group() if said else str(why).splitlines()[0]
            print(f"weir1: the tree's std and runtime are used, not those that {os.path.basename(by)} carries ({said}); going on")
            if os.path.exists(self.asked):
                os.remove(self.asked)
            return self.made("weir1", os.path.basename(by), [by, "build", *self.flags, MAIN], self.alone)

    def judged(self, by):
        """How many errors `by` finds in the source it is made from."""
        name = os.path.basename(by)
        cmd = [by, "check", "--format", "short", MAIN]
        status, said, cost = self.ran(f"{name} check", cmd, self.alone, ok=(0, 1))
        rules = collections.Counter(re.findall(r"error\[([\w-]+)\]", said))
        errors = max(sum(rules.values()), 1) if status else 0
        print(f"{'check':<8} by {name:<26} {cost}  {MAIN}: {errors or 'no'} errors")
        if errors and not rules:
            print("\n".join("  " + l for l in said.splitlines()[-20:]))
        for rule, n in rules.most_common():
            first = next(l for l in said.splitlines() if f"error[{rule}]" in l)
            print(f"  {n} {rule}, the first {first[:240]}")
        return errors

    def by_asm(self, weir):
        """The first weir by selfhost/asm.weir, the compiler alone, which `weir` and clang make: it makes
        itself, the parts of the runtime and the program, with its optimiser. Clang alone takes ten
        times as long over the whole program."""
        first = self.made("asm1", "the Rust weir, clang", [weir, "build", "selfhost/asm.weir"], self.with_c)
        with open(os.path.join(self.tree, "selfhost/tool/runtime.weir")) as f:
            listed = re.search(r"const PARTS: [^=]*= \[(.*?)\];", f.read(), re.S)
        # `beside` stands for `alone` and `pages` in a program that is linked with C's library.
        parts = [p for p in re.findall(r'"(\w+)"', listed[1]) if p != "beside"]
        start = time.monotonic()

        def compiled(part):
            to = self.at(part + ".o")
            with open(to, "wb") as o:
                cmd = [first, "--library", f"selfhost/rt/{part}.weir"]
                r = subprocess.run(cmd, cwd=self.tree, env=self.alone, stdout=o, stderr=subprocess.PIPE)
            if r.returncode != 0:
                raise Failed(f"selfhost/rt/{part}.weir by asm1: {r.stderr.decode()}")
            return to

        with concurrent.futures.ThreadPoolExecutor(4) as pool:
            objects = list(pool.map(compiled, parts))
        bytes = sum(map(os.path.getsize, objects))
        wall = time.monotonic() - start
        print(f"{'rt':<8} by {'asm1':<26} {wall:7.1f} s {len(objects)} objects, {bytes:,} bytes")
        second = self.made("asm2", "asm1", [first, "-O", "selfhost/asm.weir", *objects], self.alone)
        return self.made("weir1", "asm2", [second, "-O", "--sealed", MAIN, *objects], self.alone)

    def packed(self, by):
        """`by` made one file with what it reads, in the place of the last."""
        with open(os.path.join(self.tree, "selfhost/tool/packed.weir")) as f:
            listed = re.search(r"const READ: [^=]*= \[(.*?)\];", f.read(), re.S)
        for path in re.findall(r'"([^"]+)"', listed[1]):
            to = os.path.join(self.tree, path)
            if not os.path.exists(to):
                os.makedirs(os.path.dirname(to), exist_ok=True)
                shutil.copy(os.path.join(ROOT, path), to)
        made = self.at("weir")
        self.ran("pack", [by, "pack", by, made], self.alone)
        os.makedirs(os.path.dirname(OURS), exist_ok=True)
        shutil.copy(made, OURS + ".new")
        os.replace(OURS + ".new", OURS)


def same(a, b):
    with open(a, "rb") as f, open(b, "rb") as g:
        return f.read() == g.read()


def explained(boot, a, b, by_a, by_b):
    """Prints what is known of why the compilers `by_a` and `by_b` made different programs of one
    source: where these differ, whether a compiler differs from itself, and a small program that shows it."""
    print("\n".join(compared(Elf(a), Elf(b))))
    for by, made in ((by_a, a), (by_b, b)):
        name = os.path.basename(by)
        again = boot.at(os.path.basename(made) + ".again")
        boot.ran(name, [by, "build", *boot.flags, MAIN, "-o", again], boot.alone)
        if not same(made, again):
            print(f"{name} makes another program of the same source each time, or on other cpus:")
            print("\n".join(compared(Elf(made), Elf(again))))
            return
        os.remove(again)
    print("each of the two makes the same again: one of them is itself compiled wrong")
    examples = os.path.join(ROOT, "examples")
    programs = [os.path.join(examples, f) for f in os.listdir(examples) if f.endswith(".weir")]
    boot_small = os.path.join(boot.tree, "small.weir")
    tried = 0
    for path in sorted(programs, key=os.path.getsize):
        shutil.copy(path, boot_small)
        outs = [boot.at("small.a"), boot.at("small.b")]
        try:
            for by, to in zip((by_a, by_b), outs):
                boot.ran("small", [by, "build", *boot.flags, "small.weir", "-o", to], boot.alone)
        except Failed:
            continue
        tried += 1
        if not same(*outs):
            print(f"the smallest program of examples/ they compile otherwise: {os.path.relpath(path, ROOT)}")
            print("\n".join(compared(Elf(outs[0]), Elf(outs[1]))))
            return
    print(f"they compile {tried} programs of examples/ alike")


def fewer(cpus):
    """Some of `cpus` for another number of threads: `weir` has one for each cpu, up to 16."""
    return set(sorted(cpus)[: 3 if len(cpus) > 4 else 1])


def first_weir(boot, last, named, rust):
    """weir1, by the self-hosted weir `last` where there is one, else by the Rust one that `rust()` answers.
    One that is only the last made here (not `named` by the caller) can be too old for the source, whose
    built-in functions it does not know, and then the Rust one makes it too."""
    if last is None:
        return boot.by_asm(rust())
    try:
        return boot.first(last)
    except Failed as why:
        if named:
            raise
        said = re.search(r"error\[.*", str(why))
        said = said.group() if said else str(why).splitlines()[0]
        name = os.path.basename(last)
        print(f"weir1: not by {name}, with its own std or the tree's ({said}): the Rust weir makes the first one")
        if os.path.exists(boot.asked):
            os.remove(boot.asked)
        return boot.by_asm(rust())


def rust_weir():
    subprocess.run(["cargo", "build", "-q", "--release"], cwd=ROOT, check=True)
    return os.path.join(ROOT, "target/release/weir")


def cores():
    return len(os.sched_getaffinity(0))


def head(boot):
    r = subprocess.run(["git", "-C", ROOT, "log", "-1", "--format=%h"], capture_output=True, text=True)
    d = subprocess.run(
        ["git", "-C", ROOT, "status", "--short", "std", "selfhost"], capture_output=True, text=True
    )
    files = [os.path.join(d, f) for d, _, fs in os.walk(boot.tree) for f in fs if f.endswith(".weir")]
    lines = 0
    for path in files:
        with open(path, "rb") as f:
            lines += f.read().count(b"\n")
    at = (r.stdout.strip() or "no commit") + (" with changes" if d.stdout else "")
    print(f"std/ and selfhost/ at {at}: {len(files):,} files, {lines:,} lines; {cores()} cores")


def main(words):
    if words[:1] == ["diff"] and len(words) == 3:
        a, b = words[1:]
        if same(a, b):
            print("the same")
            return 0
        print("\n".join(compared(Elf(a), Elf(b))))
        return 1
    start = time.monotonic()
    given = {"out": os.path.join(ROOT, "target/bootstrap")}
    asked = set()
    for w in words:
        key, eq, value = w.partition("=")
        if eq and key in ("from", "out", "rust") and value:
            given[key] = value
        elif w in ("rust", "diverse", "unchecked", "plain", "lines"):
            asked.add(w)
        else:
            print(__doc__, file=sys.stderr)
            return 2
    last = os.path.abspath(given["from"]) if "from" in given else None
    if last is None and "rust" not in asked | set(given) and os.path.exists(OURS):
        last = OURS
    boot = Bootstrap(given["out"])
    if "lines" in asked:
        boot.flags.append("-g")
    if "plain" in asked:
        boot.flags.remove("-O")
    head(boot)
    rust = functools.cache(lambda: os.path.abspath(given["rust"]) if "rust" in given else rust_weir())
    weir1 = first_weir(boot, last, "from" in given, rust)
    weir2 = boot.next("weir2", weir1)
    # The check and the last build are of one program and one source, side by side.
    with concurrent.futures.ThreadPoolExecutor(1) as beside:
        errors = None if "unchecked" in asked else beside.submit(boot.judged, weir2)
        few = fewer(os.sched_getaffinity(0))
        weir3 = boot.next("weir3", weir2, few)
        errors = errors.result() if errors else 0
    good = same(weir2, weir3)
    if good:
        print(
            f"weir2 = weir3, byte for byte, made on {cores()} cpus and on {len(few)}; no C toolchain was "
            "reached for, and neither needs a loader"
        )
    else:
        print("weir2 and weir3 DIFFER")
        explained(boot, weir2, weir3, weir1, weir2)
    if "diverse" in asked:
        # At -O0: it makes one program, and clang takes longer over it at -O2 than that saves.
        llvm1 = boot.made("llvm1", "the Rust weir, clang", [rust(), "build", MAIN], boot.with_c)
        llvm2 = boot.next("llvm2", llvm1)
        if same(weir2, llvm2):
            print("weir2 = llvm2: a weir that Rust and LLVM compiled and one that Weir did make the same")
        else:
            good = False
            print("weir2 and llvm2 DIFFER")
            explained(boot, weir2, llvm2, weir1, llvm1)
    if not good:
        print(f"bootstrap: FAILED: two compilers of one source differ; {boot.shown(boot.out)}")
        return 1
    if errors:
        print(f"bootstrap: a fixed point, but weir2 refuses the source it is made from; {boot.shown(weir2)}")
        return 3
    boot.packed(weir2)
    judged = "" if "unchecked" not in asked else ", its source not judged"
    print(f"bootstrap: ok{judged}, in {time.monotonic() - start:.0f} s; {os.path.relpath(OURS)}")
    return 0


if __name__ == "__main__":
    # Each step's line as it ends, into a pipe too.
    sys.stdout.reconfigure(line_buffering=True)
    try:
        sys.exit(main(sys.argv[1:]))
    except Failed as e:
        print(f"bootstrap: FAILED: {e}", file=sys.stderr)
        sys.exit(2)
