#!/usr/bin/env python3
"""The route matrices' driver (tests/matrices/list.txt; docs/debugging.md "A hole class").

usage: scripts/matrices.py oracle [--gate] [name...]     (WEIR=<binary>, default target/release/weir)
       scripts/matrices.py diff <base weir> <new weir> [name...]
       scripts/matrices.py emit <dir> [name...]            (WEIR=<binary>, default target/release/weir)
       scripts/matrices.py selftest                        (WEIR=<binary>, default target/release/weir)

Each matrix is a generator `tests/matrices/<name>/routes.py --emit DIR` writing its programs as
`DIR/<name>-<row>.w` (`.weir` for a surface program); the interpreter's monitors are the oracle.

Every command fails, naming the programs, on a program that does not parse: `weir check` stops at
W-Parse, or a surface program at elaboration (any `S-` rule: an unknown name, a surface type
error), so it never reaches the checker's rules and its row, read as rejected, tests nothing
(decision 8220; 617 such programs in four matrices went unseen until decision 8165). No list
excuses one: the generator is fixed, or it stops emitting a row the language cannot spell.

oracle  `weir check` every program; on each accepted one `weir run --unchecked` and
        `weir explore --unchecked --jobs 1`, both at fuel 300 000 and 120 s (the bounds the
        r7100 matrices ran at). A HOLE (accepted, a monitor fires) or a check that neither
        accepts nor rejects (a panic, a timeout) fails the run unless tests/matrices/known-holes.txt
        lists it with its decision; a listed row that no longer fails fails the run too (stale: the
        fix retires the line). `--gate` takes each matrix's sample (list.txt's third column, every
        known row included), the subset `just check` runs, so it sees an unparsed program only in
        its sample; `just land` runs a matrix whose generator changed whole.
        The audit (decision 8281): each generator's docstring declares the rules its rows are
        about on a line `Subject rules: R-Loan R-Spawn …`; a rejected program none of whose
        rules is in that list fails the run (its rejection is incidental: it tests nothing the
        matrix names), as does a matrix run whole with no accepted program (nothing shows the
        generator can write a program the checker takes) and a generator with no such line.
        The rows' check costs nothing, so `--gate` runs it on its sample; the accepted count
        only on a matrix it runs whole.
diff    both binaries check every program; the new one's monitors run wherever either accepts.
        Prints the programs by class: HOLE (new accepts, a monitor fires), closed (base accepted,
        new rejects, a monitor fires), PRECISION (base accepted, new rejects, none fires), gained
        (base rejected, new accepts, none fires), output-only (same verdict, other diagnostics),
        UNPARSED (the new binary does not parse it). Fails on a HOLE the known list does not hold,
        on every HOLE the base refused (decision 7376), listed or not, and on an UNPARSED program.
        The whole table goes to target/matrices/diff.txt.
emit    every matrix's programs under <dir>/<name>/ (spikes/r7100-loan/entry-merge/diff.sh), each
        checked (the oracle's cache) so that one that does not parse fails it.
selftest  a scratch matrix of one program that parses and one that does not, under a scratch
        list.txt: emit, oracle and diff must each fail naming the second and only it; and three
        scratch matrices for the audit, whose oracle must fail naming exactly the program
        rejected outside its subject, the matrix with no accepted program and the generator
        with no `Subject rules:` line (`just check`).

Results are cached per (binary hash, program hash) under target/matrices/cache/, so a rerun pays
only for what changed. Workers: WEIR_TEST_JOBS, else the cpus this process may run on. Each
command runs under a data-size limit of 8 GiB (the scripts' former `MemoryMax=8G` scope).
`WEIR_KNOWN_HOLES=<file>` reads that list instead of known-holes.txt (a scratch copy, to test that
an unlisted HOLE fails without editing the real one).
"""
import hashlib, json, os, random, re, resource, shutil, subprocess, sys, tempfile, threading, time
from concurrent.futures import ThreadPoolExecutor, as_completed

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LIST = os.path.join(ROOT, "tests/matrices/list.txt")
KNOWN = os.environ.get("WEIR_KNOWN_HOLES") or os.path.join(ROOT, "tests/matrices/known-holes.txt")
OUT = os.path.join(ROOT, "target/matrices")
# How many builds' answers stay in the cache.
KEPT = 8
FUEL, TIMEOUT, DATA_KIB = "300000", 120, 8 * 1024 * 1024
VIOLATION = re.compile(r"violation\[([a-z-]+)\]")
RULE = re.compile(r"error\[([A-Za-z0-9-]+)\]")
# A generator's declaration of the rules its rows are about (the audit, decision 8281).
SUBJECT = re.compile(r"^Subject rules: (.+)$", re.M)
# R-Bound reports a capability that misses a callee's bound and names the rule that asked for
# it (`h: shared` required: R-Loan: …): the audit counts that rule as reported too.
BOUND_LINE = re.compile(r"error\[R-Bound\]: ([^\n]*)")
BOUND_FOR = re.compile(r"required: (R-[A-Za-z]+)")
# The diagnostics of a program that never reached the checker's rules.
UNPARSED = re.compile(r"error\[(W-Parse|S-[A-Za-z]+)\]: ([^\n]*)")


def manifest():
    """`[(name, generator, sample or None)]` in list.txt's order."""
    rows = []
    for line in open(LIST):
        f = line.split("#", 1)[0].split()
        if f:
            rows.append((f[0], f[1], int(f[2]) if len(f) > 2 else None))
    return rows


def known():
    """`{(matrix, file): decision}` from known-holes.txt."""
    out = {}
    for line in open(KNOWN):
        f = line.split("#", 1)[0].split()
        if f:
            out[(f[0], f[1])] = f[2]
    return out


def select(names):
    rows = manifest()
    unknown = set(names) - {n for n, _, _ in rows}
    if unknown:
        sys.exit(f"matrices: no matrix named {', '.join(sorted(unknown))} in tests/matrices/list.txt")
    return [r for r in rows if not names or r[0] in names]


def emit(name, gen, d):
    shutil.rmtree(d, ignore_errors=True)
    subprocess.run([sys.executable, "-B", os.path.join(ROOT, gen), "--emit", d], check=True)
    files = sorted(os.listdir(d))
    bad = [f for f in files if not f.startswith(f"{name}-")]
    if bad:
        sys.exit(f"matrices: {gen} wrote {bad[0]}, not named `{name}-<row>`")
    return files


def jobs():
    return int(os.environ.get("WEIR_TEST_JOBS") or len(os.sched_getaffinity(0)))


class Width:
    """`run` calls a function once fewer than `jobs()` calls run, counted anew at each: under `just
    land` (WEIR_TEST_WIDEST, the most threads worth starting), this process is given cpus as it
    runs. Leaves the seconds its longest call took in WEIR_TEST_LONGEST."""

    def __init__(self):
        self.cv, self.held, self.longest = threading.Condition(), 0, 0.0
        self.widest = int(os.environ.get("WEIR_TEST_WIDEST") or jobs())

    def run(self, fn, *args):
        with self.cv:
            while self.held >= jobs():
                self.cv.wait(0.1)
            self.held += 1
        t = time.time()
        try:
            return fn(*args)
        finally:
            with self.cv:
                self.held -= 1
                self.cv.notify()
                if time.time() - t > self.longest and "WEIR_TEST_LONGEST" in os.environ:
                    self.longest = time.time() - t
                    with open(os.environ["WEIR_TEST_LONGEST"], "w") as f:
                        f.write(f"{self.longest:.1f}\n")


WIDTH = Width()


def digest(path):
    h = hashlib.sha256()
    with open(path, "rb") as fh:
        for chunk in iter(lambda: fh.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def sh(cmd, cwd):
    """`(exit, stdout + stderr)` under the time and data-size bounds; exit 124 on a timeout."""
    wrap = ["sh", "-c", f'ulimit -d {DATA_KIB}; exec "$@"', "sh"] + cmd
    try:
        r = subprocess.run(wrap, cwd=cwd, capture_output=True, text=True, timeout=TIMEOUT, errors="replace")
        return r.returncode, r.stdout + r.stderr
    except subprocess.TimeoutExpired:
        return 124, "timeout"


def diagnostic_lines(out):
    """`weir check --format json`'s document as one line per diagnostic, note and fix,
    `file:line:col: error[RULE]: message`: what every binary prints alike, whatever its default
    text layout, so a base before a layout change compares with a binary after it. Output that is
    no such document (a timeout, a crash, a usage error) is kept as it is."""
    try:
        ds = json.loads(out)["diagnostics"]
    except (ValueError, KeyError, TypeError):
        return out
    at = lambda l: f"{l['file']}:{l['line']}:{l['col']}"
    lines = []
    for x in ds:
        lines.append(f"{at(x['primary'])}: {x['severity']}[{x['rule']}]: {x['message']}")
        lines += [f"{at(n['location'])}: note: {n['message']}" for n in x["notes"]]
        lines += [f"{at(fx['edits'][0]['location'] if fx['edits'] else x['primary'])}: help: {fx['title']}"
                  for fx in x["fixes"]]
    return "".join(line + "\n" for line in lines)


class Cache:
    """One binary's results, keyed by program hash: `c` its check `[exit, output]` (the file's name
    written `{file}`), `m` the monitors its unchecked run and exploration fired."""

    def __init__(self, binary):
        self.source = os.path.realpath(binary)
        if not os.access(self.source, os.X_OK):
            sys.exit(f"matrices: {binary} is not an executable")
        os.makedirs(f"{OUT}/cache", exist_ok=True)
        # A build running beside this one relinks `target/release/weir` (rule 30), and a program
        # checked in that instant exits 127: run a copy of the binary, named for its content.
        tmp = f"{OUT}/cache/{os.getpid()}.bin"
        shutil.copy2(self.source, tmp)
        key = digest(tmp)[:32]
        self.binary = f"{OUT}/cache/{key}.bin"
        os.replace(tmp, self.binary)
        # `check` keeps `diagnostic_lines`, not a binary's text layout: a new cache file for it.
        self.path = f"{OUT}/cache/{key}.lines.jsonl"
        self.c, self.m = {}, {}
        if os.path.exists(self.path):
            for line in open(self.path):
                try:
                    e = json.loads(line)
                except ValueError:
                    continue  # a line an interrupted run left half written
                (self.c if "c" in e else self.m)[e["k"]] = e.get("c", e.get("m"))
        self.fh = open(self.path, "a")
        # Each build the matrices run on leaves some 200 MB here, and only the last few are asked again.
        os.utime(self.path)
        keys = sorted(
            (os.path.getmtime(f"{OUT}/cache/{f}"), f.split(".")[0]) for f in os.listdir(f"{OUT}/cache") if f.endswith("jsonl")
        )
        kept = {k for _, k in keys[-KEPT:]}
        for f in os.listdir(f"{OUT}/cache"):
            at = f"{OUT}/cache/{f}"
            if f.split(".")[0] not in kept and os.path.getmtime(at) < time.time() - 86400:
                os.remove(at)

    def put(self, kind, key, value):
        getattr(self, kind)[key] = value
        # A check the shell could not start, or that timed out, says nothing of the program: this
        # run reports it and the next asks again (a cached exit 127 failed a second landing).
        if kind == "c" and value[0] in (124, 126, 127):
            return
        self.fh.write(json.dumps({"k": key, kind: value}) + "\n")

    def check(self, d, f):
        rc, out = sh([self.binary, "check", "--format", "json", f], d)
        return [rc, diagnostic_lines(out).replace(f, "{file}")]

    def monitors(self, d, f):
        _, run = sh([self.binary, "run", "--unchecked", "--max-fuel", FUEL, f], d)
        _, exp = sh([self.binary, "explore", "--unchecked", "--jobs", "1", "--max-fuel", FUEL, f], d)
        fired = set(VIOLATION.findall(run + exp))
        # A `raw` violation in a program with an `unsafe` block is that block's bug (decision 65).
        if "raw" in fired and "unsafe" in open(os.path.join(d, f)).read():
            fired.discard("raw")
        return sorted(fired)


def fill(pool, cache, kind, todo):
    """Runs `cache.<kind>` over `todo` (`[(key, dir, file)]`), recording each result."""
    fn = cache.check if kind == "c" else cache.monitors
    futs = {pool.submit(WIDTH.run, fn, d, f): k for k, d, f in todo}
    for fut in as_completed(futs):
        cache.put(kind, futs[fut], fut.result())
    cache.fh.flush()


def programs(name, gen, sample, gate, listed):
    """`(dir, [(file, key)])`: the matrix's programs (its gate sample under --gate)."""
    d = f"{OUT}/emit/{name}"
    files = emit(name, gen, d)
    if gate and sample is not None and sample < len(files):
        keep = set(random.Random(name).sample(files, sample)) | (listed & set(files))
        files = [f for f in files if f in keep]
    return d, keyed(d, files)


def keyed(d, files):
    """`[(file, key)]`, the key a program's cache key (its extension and text)."""
    out = []
    for f in files:
        with open(os.path.join(d, f), "rb") as fh:
            out.append((f, hashlib.sha256(os.path.splitext(f)[1].encode() + b"\0" + fh.read()).hexdigest()[:32]))
    return out


def unparsed(name, d, progs, results):
    """The failure lines of the programs whose check (`results[key]`, `[exit, output]`) never
    reached the checker's rules (UNPARSED), each saved under target/matrices/failed/."""
    out = []
    for f, k in progs:
        m = UNPARSED.search(results[k][1])
        if results[k][0] != 0 and m:
            out.append(f"{name} {f}: does not parse: {m.group(1)}: {m.group(2)} ({save(d, f)})")
    return out


def subject(gen):
    """The rules a matrix's rows are about: its generator's `Subject rules:` line, or None."""
    with open(os.path.join(ROOT, gen)) as fh:
        m = SUBJECT.search(fh.read())
    return set(m.group(1).split()) if m else None


def audit(name, gen, d, progs, results, whole):
    """The audit's failure lines (decision 8281): a generator with no `Subject rules:` line; a
    matrix run `whole` that accepts no program; each program rejected (and parsed) by rules none
    of which is in its subject, saved under target/matrices/failed/."""
    subj = subject(gen)
    if subj is None:
        return [f"{name}: {gen} declares no `Subject rules:` line (the rules its rows are about)"]
    out = []
    if whole and progs and all(results[k][0] != 0 for _, k in progs):
        out.append(f"{name}: no program accepted: no row shows the generator can write a program the checker "
                   "takes, so each rejection may be incidental; add an accepted neighbour")
    for f, k in progs:
        rc, text = results[k]
        found = set(RULE.findall(text)) | {r for line in BOUND_LINE.findall(text) for r in BOUND_FOR.findall(line)}
        if rc == 1 and not UNPARSED.search(text) and not found & subj:
            out.append(f"{name} {f}: rejected only by {','.join(sorted(found)) or '-'}, outside its subject "
                       f"({' '.join(sorted(subj))}) ({save(d, f)})")
    return out


def cpu():
    r = resource.getrusage(resource.RUSAGE_CHILDREN)
    return r.ru_utime + r.ru_stime


def rules(out):
    return ",".join(sorted(set(RULE.findall(out)))) or "-"


def save(d, f):
    os.makedirs(f"{OUT}/failed", exist_ok=True)
    shutil.copy(os.path.join(d, f), f"{OUT}/failed/{f}")
    return os.path.relpath(f"{OUT}/failed/{f}", ROOT)


def oracle(argv):
    gate = "--gate" in argv
    names = [a for a in argv if a != "--gate"]
    cache = Cache(os.environ.get("WEIR") or os.path.join(ROOT, "target/release/weir"))
    listed = known()
    print(f"matrices: oracle {cache.source} ({os.path.basename(cache.path)[:12]}), {jobs()} workers"
          + (", gate samples" if gate else ""))
    failures, total = [], [0, 0, 0.0]
    with ThreadPoolExecutor(WIDTH.widest) as pool:
        for name, gen, sample in select(names):
            t, c0 = time.time(), cpu()
            mine = {f: dec for (m, f), dec in listed.items() if m == name}
            d, progs = programs(name, gen, sample, gate, set(mine))
            fill(pool, cache, "c", [(k, d, f) for f, k in progs if k not in cache.c])
            acc = [(f, k) for f, k in progs if cache.c[k][0] == 0]
            fill(pool, cache, "m", [(k, d, f) for f, k in acc if k not in cache.m])
            bad = unparsed(name, d, progs, cache.c)
            off = audit(name, gen, d, progs, cache.c, len(progs) == len(os.listdir(d)))
            failures += bad + off
            holes = known_seen = 0
            for f, k in progs:
                rc, out = cache.c[k]
                why = (f"HOLE: accepted, {', '.join('violation[' + m + ']' for m in cache.m[k])}"
                       if rc == 0 and cache.m[k] else None if rc in (0, 1) else f"ERROR: check exit {rc}")
                if why and f in mine:
                    known_seen += 1
                elif why:
                    holes += 1
                    failures.append(f"{name} {f}: {why} ({save(d, f)})")
                elif f in mine:
                    failures.append(f"{name} {f}: stale known hole (decision {mine[f]}): it no longer fails; "
                                    "delete the line from tests/matrices/known-holes.txt")
            emitted = {f for f, _ in progs}
            failures += [f"{name} {f}: known hole (decision {dec}) names no program of the matrix; delete or "
                         "rename its line in tests/matrices/known-holes.txt" for f, dec in mine.items() if f not in emitted]
            spent = cpu() - c0
            total[0] += len(progs)
            total[1] += spent
            total[2] += time.time() - t
            print(f"{name}: {len(progs)} programs, {len(acc)} accepted, {len(bad)} unparsed, {holes} failing, "
                  f"{known_seen} known, {len(off)} audit; {spent:.1f} CPU-s, {time.time() - t:.1f} s", flush=True)
    for line in failures:
        print(line)
    print(f"matrices: {total[0]} programs, {total[1]:.1f} CPU-s, {total[2]:.1f} s")
    if failures:
        print(f"matrices: FAILED ({len(failures)} rows)")
        return 1
    print("matrices: ok")
    return 0


def diff(argv):
    if len(argv) < 2:
        sys.exit(__doc__)
    base, new = Cache(argv[0]), Cache(argv[1])
    listed = known()
    print(f"matrices: diff {base.source} -> {new.source}, {jobs()} workers")
    classes = {c: [] for c in ("HOLE", "closed", "PRECISION", "gained", "output-only", "ERROR", "UNPARSED")}
    failing = 0
    with ThreadPoolExecutor(WIDTH.widest) as pool:
        for name, gen, _ in select(argv[2:]):
            t, c0 = time.time(), cpu()
            d, progs = programs(name, gen, None, False, set())
            for cache in (base, new):
                fill(pool, cache, "c", [(k, d, f) for f, k in progs if k not in cache.c])
            either = [(k, d, f) for f, k in progs if 0 in (base.c[k][0], new.c[k][0])]
            fill(pool, new, "m", [x for x in either if x[0] not in new.m])
            counts = {}
            for f, k in progs:
                (rb, ob), (rn, on) = base.c[k], new.c[k]
                fired = new.m.get(k, [])
                mon = ",".join(fired) or "-"
                if rn not in (0, 1):
                    cls, note = "ERROR", f"new check exit {rn}"
                elif rn == 1 and UNPARSED.search(on):
                    m = UNPARSED.search(on)
                    cls, note = "UNPARSED", f"{m.group(1)}: {m.group(2)}"
                elif rn == 0 and fired:
                    dec = listed.get((name, f))
                    cls = "HOLE"
                    note = (f"REGRESSION: base refused ({rules(ob)}), {mon}" if rb != 0
                            else f"known (decision {dec}), {mon}" if dec else mon)
                    failing += rb != 0 or not dec
                elif rb == 0 and rn != 0:
                    cls, note = ("closed" if fired else "PRECISION"), f"new {rules(on)}, {mon}"
                elif rb != 0 and rn == 0:
                    cls, note = "gained", f"base {rules(ob)}"
                elif ob != on:
                    cls, note = "output-only", f"exit {rn}"
                else:
                    continue
                failing += cls in ("ERROR", "UNPARSED")
                counts[cls] = counts.get(cls, 0) + 1
                classes[cls].append(f"{f}  {note}")
            print(f"{name}: {len(progs)} programs; " + ("; ".join(f"{c} {n}" for c, n in counts.items()) or "same")
                  + f"; {cpu() - c0:.1f} CPU-s, {time.time() - t:.1f} s", flush=True)
    os.makedirs(OUT, exist_ok=True)
    with open(f"{OUT}/diff.txt", "w") as fh:
        for cls, rows in classes.items():
            fh.write(f"## {cls} ({len(rows)})\n" + "".join(r + "\n" for r in rows))
    for cls, rows in classes.items():
        if rows:
            print(f"{cls} ({len(rows)}):")
            for r in rows[:20]:
                print(f"  {r}")
            if len(rows) > 20:
                print(f"  ... {len(rows) - 20} more in target/matrices/diff.txt")
    if failing:
        print(f"matrices-diff: FAILED ({failing} rows: a HOLE not known, a regression, a check error or a "
              "program that does not parse)")
        return 1
    print("matrices-diff: ok")
    return 0


def emit_all(out, names):
    """`emit`: every selected matrix's programs under `out/<name>/`, each checked; 1 when one does
    not parse."""
    cache = Cache(os.environ.get("WEIR") or os.path.join(ROOT, "target/release/weir"))
    bad, total = [], 0
    with ThreadPoolExecutor(WIDTH.widest) as pool:
        for name, gen, _ in select(names):
            d = os.path.join(out, name)
            progs = keyed(d, emit(name, gen, d))
            fill(pool, cache, "c", [(k, d, f) for f, k in progs if k not in cache.c])
            bad += unparsed(name, d, progs, cache.c)
            total += len(progs)
    for line in bad:
        print(line, file=sys.stderr)
    if bad:
        print(f"matrices: emit FAILED: {len(bad)} of {total} programs do not parse", file=sys.stderr)
        return 1
    print(f"matrices: emit {total} programs, every one parses")
    return 0


def selftest():
    """A scratch matrix (list.txt, known list and output tree under a temporary directory) of a
    program that parses and is accepted, one that does not parse and a surface one naming an
    unknown type: emit, oracle and diff must each exit 1 and name exactly the last two. Then the
    audit's: `aud` (subject R-Loan) with an accepted program, one R-Loan rejects and one only
    W-Type rejects; `none` whose one program R-Loan rejects; `nosub` with no `Subject rules:`
    line: the oracle must exit 1 naming exactly `aud-type.w`, `none` and `nosub`."""
    global LIST, KNOWN, OUT
    import contextlib, io
    binary = os.environ.get("WEIR") or os.path.join(ROOT, "target/release/weir")
    ok, loan = "fn main() -> Int { 1 }\n", "fn main() -> Int { let n = 0; let a = &mut n; let s = &n; *a = 5; *s }\n"
    progs = {"ok.w": ok, "parse.w": "fn main() -> Int { 1;; }\n",
             "name.weir": "fn main() -> Int {\n    let b: Buf<Int> = Buf::new();\n    0\n}\n"}
    want = ["self-name.weir", "self-parse.w"]
    wrong = []

    def scratch(tmp, name, programs, subj):
        gen = os.path.join(tmp, f"{name}.py")
        with open(gen, "w") as fh:
            fh.write(f'"""Scratch matrix.\n\nSubject rules: {subj}\n"""\n' if subj else "")
            fh.write(f"import os, sys\nos.makedirs(sys.argv[2], exist_ok=True)\nfor n, s in {programs!r}.items():\n"
                     f"    open(os.path.join(sys.argv[2], '{name}-' + n), 'w').write(s)\n")
        return f"{name} {gen}\n"

    def capture(run):
        text = io.StringIO()
        with contextlib.redirect_stdout(text), contextlib.redirect_stderr(text):
            code = run()
        return code, text.getvalue()

    with tempfile.TemporaryDirectory() as tmp:
        LIST, KNOWN, OUT = (os.path.join(tmp, n) for n in ("list.txt", "known.txt", "out"))
        with open(LIST, "w") as fh:
            fh.write(scratch(tmp, "self", progs, "R-Loan"))
        open(KNOWN, "w").close()
        runs = {"emit": lambda: emit_all(os.path.join(tmp, "emitted"), []), "oracle": lambda: oracle([]),
                "diff": lambda: diff([binary, binary])}
        for cmd, run in runs.items():
            code, text = capture(run)
            # Each command names an unparsed program on a line with its first diagnostic's rule.
            named = sorted({f for line in text.splitlines() if "W-Parse" in line or "S-Name" in line
                            for f in (f"self-{p}" for p in progs) if f in line})
            if code != 1 or named != want:
                wrong.append(f"{cmd}: exit {code}, named {named or 'none'}, want exit 1 naming {want}:\n" + text)
        with open(LIST, "w") as fh:
            fh.write(scratch(tmp, "aud", {"ok.w": ok, "loan.w": loan, "type.w": "fn main() -> Int { true }\n"},
                             "R-Loan")
                     + scratch(tmp, "none", {"loan.w": loan}, "R-Loan") + scratch(tmp, "nosub", {"ok.w": ok}, None))
        code, text = capture(lambda: oracle([]))
        named = sorted({m.group(1) for line in text.splitlines()
                        for m in [re.match(r"\S+ (\S+): rejected only by", line)
                                  or re.match(r"(\S+): (?:no program accepted|\S+ declares no)", line)] if m})
        if code != 1 or named != ["aud-type.w", "none", "nosub"]:
            wrong.append(f"audit: exit {code}, named {named or 'none'}, want exit 1 naming "
                         f"['aud-type.w', 'none', 'nosub']:\n" + text)
    for w in wrong:
        print(f"matrices: selftest: {w}")
    print("matrices: selftest " + ("FAILED" if wrong else "ok"))
    return 1 if wrong else 0


def main():
    if len(sys.argv) < 2 or sys.argv[1] not in ("oracle", "diff", "emit", "selftest"):
        sys.exit(__doc__)
    if sys.argv[1] == "emit":
        if len(sys.argv) < 3:
            sys.exit(__doc__)
        return emit_all(sys.argv[2], sys.argv[3:])
    if sys.argv[1] == "selftest":
        return selftest()
    return oracle(sys.argv[2:]) if sys.argv[1] == "oracle" else diff(sys.argv[2:])


if __name__ == "__main__":
    sys.exit(main())
