#!/usr/bin/env python3
"""How far Kernel W reaches over the holes, the corpus and the route matrices
(docs/research/kernel-reach.md, whose tables this prints).

usage: scripts/kernel_reach.py run <out>      measure, write <out>/reach.json, print the tables
       scripts/kernel_reach.py report <out>   print the tables from <out>/reach.json
       scripts/kernel_reach.py mut <out>      the `&mut` sub-slices' reach (FragCount `--table`)

`run` needs `target/release/weir` (WEIR=<binary>) and the model built (`lake build kw
KW.Refine.FragFacts` in model/). Workers: WEIR_TEST_JOBS, else the cpus this process may run on.
`report` reads the programs again for their text constructs (`FEATURES`), so <out>/matrices/ must
still be there. A rerun into the same <out> keeps each program's record while the program's text
and both binaries are unchanged.

Programs:
- the hole decisions from 6397 on (`HOLE_TAG`, scripts/metrics.py's, or a `Finding: hole`, `an
  older hole` or `Known gap:` title; minus the titles saying `not a hole`), each with the
  witnesses it names: the corpus reject cases `R-…` its title or body names; the `.w`/`.weir`
  files under the `spikes/`
  (or `/var/tmp/`) paths it names, resolved by file name or stem among the tokens of its text,
  else every program of a named witness directory holding at most 30; the probes `pN` of a round
  r7100 audit it names (`AUDITS`); and the route-matrix rows tests/matrices/known-holes.txt files
  under it;
- every corpus case (tests/corpus/{accept,reject}/*.w);
- every program of the 36 route matrices (`scripts/matrices.py emit`, into <out>/matrices/).

Per program: `weir kernel` (exit 0 inside Kernel W, 2 outside with the first construct its walk
meets, `src/kernel/`); inside, model/judge.sh's `judge_one` (weir's and `kw`'s verdicts and
(rule, line) sets, kw's run, check₂'s proof levels: W₂ ∪ W₃ is `kw_check_sound_W3`'s fragment)
and `FragW4R ∧ DeclW3` (the refinement fragment, model/scripts/FragCount.lean's `fragB`/`declB` on
the tree's own `codeS1`, run on the exports). Beside that, the constructs of `FEATURES` a program's
text shows (a regex over the source without comments: a heuristic, never a substitute for `weir
kernel`, which names only the first construct outside).
"""
import collections, hashlib, json, os, pathlib, re, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor

ROOT = pathlib.Path(__file__).resolve().parent.parent
WEIR = os.environ.get("WEIR") or str(ROOT / "target/release/weir")
KW = ROOT / "model/.lake/build/bin/kw"
FROM = 6397

TITLE = re.compile(r"^(\d+)\. \*(.*?)\.?\*(?:\s|$)")
HOLE_TAG = re.compile(r"\((?:[^()]{0,40}[;,]\s*)?(?:reported\s+)?holes?\b|unchecked-run hole")
OTHER_HOLE = re.compile(r"^Finding: (?:hole\b|.*\bR-Loan hole\b)|\ban older hole\b|^Known gap:")
NOT_HOLE = re.compile(r"not a (?:monitor )?hole")
CASE = re.compile(r"\b(R-[A-Za-z0-9][A-Za-z0-9-]*[A-Za-z0-9])")
WPATH = re.compile(r"((?:spikes|/var/tmp)/[A-Za-z0-9_.\-/]*)")
TOKEN = re.compile(r"[A-Za-z0-9_][A-Za-z0-9_.\-]*")
ERROR = re.compile(r"^\s*//~ ERROR (\S+) @")
# Round r7100's audits, named in titles by name, their probes by number (`p25`, `p16b`).
AUDITS = {"LoanAudit": "spikes/r7100-loan/audit/loan", "EntryAudit": "spikes/r7100-loan/audit/entry",
          "CarriedAudit": "spikes/r7100-loan/audit/carried"}
PROBE = re.compile(r"\b(p\d+[a-z]?)\b")

HANDLE = r"(?:Ref|Gen|Rc|Arc|Mutex)\["
HANDLER_FIELDS = re.compile(r"\bhandler\s+\w+\s*(?:\[[^\]]*\])?\s*\(([^)]*)\)")
STRUCT = re.compile(r"\bstruct\s+(\w+)[^{;]*\{([^}]*)\}")


def handle_state(src):
    return any(re.search(HANDLE, m.group(1)) for m in HANDLER_FIELDS.finditer(src))


def mut_payload(src):
    """An `&mut` in a handle's payload: `Gen[_] &mut Int`, or a struct with an `&mut` field."""
    names = [m.group(1) for m in STRUCT.finditer(src) if "&mut" in m.group(2)]
    alt = "|".join(map(re.escape, names)) + ("|" if names else "") + "&mut"
    return bool(re.search(HANDLE + r"[^\]]*\]\s*(?:&\s*)?(?:" + alt + r")\b", src))


# Constructs read off a program's text. The first six are outside Kernel W (`weir kernel` names
# the first it meets); the last five are inside it but outside every proved fragment.
FEATURES = {
    "closure": lambda s: re.search(r"\|[^|\n]*\|\s*->|:\s*&?(?:mut\s+)?fn\s*[\[(]|\bdyn\b", s),
    "Rc/Arc/Mutex": lambda s: re.search(r"\b(?:Rc|Arc|Mutex)\[|\b(?:rc|arc|mutex)\s*[\[(]", s),
    "spawn/executor": lambda s: re.search(
        r"\bspawn|\b(?:Nursery|NurseryOn|LocalExecutor|WorkStealing|Spawn)\b|\belsewhere\s*\(|\bcross\b", s),
    "par": lambda s: re.search(r"\bpar\b", s),
    "loop/exit": lambda s: re.search(r"\b(?:loop|while|break|continue|return)\b|\bfor\s+\w+\s+in\b", s),
    "generic": lambda s: re.search(r"\b(?:fn|struct|enum|effect|handler)\s+\w+\s*<", s),
    "&mut": lambda s: re.search(r"&mut\b", s),
    "handle in handler state": handle_state,
    "&mut in a handle's payload": mut_payload,
    "shared handler": lambda s: re.search(r"\bhandler\b[^{\n]*\bshared\b", s),
    "struct with fields": lambda s: any(m.group(2).strip() for m in STRUCT.finditer(s)),
}
OUTSIDE_FEATURES = list(FEATURES)[:6]
INSIDE_FEATURES = list(FEATURES)[6:]

# The construct classes of table 4: the first exclusion `weir kernel` names, by pattern, each with
# the `FEATURES` entry that shows it in a program's text, if any.
CLASSES = [
    ("closure (literal, `fn` type, `dyn`)", r"^closure$|^`fn` type$|`dyn`", "closure"),
    ("`Rc`, `Arc`, `Mutex`, `Lock`", r"`Rc`|`Arc`|^`rc`|^`arc`|`Mutex`|`Lock`|`Atomic`", "Rc/Arc/Mutex"),
    ("spawn, nursery, executors, `cross`, `Waker`",
     r"Nursery|Spawn|Executor|WorkStealing|`cross`|`spawn|elsewhere|Waker|`move", "spawn/executor"),
    ("`par`", r"^`par`$", "par"),
    ("loops and exits", r"^`(?:loop|for|while|break|continue|return)`$", "loop/exit"),
    ("generic items, type arguments", r"generic|type argument|type parameter", "generic"),
    ("`limit`, `within` limits, bounds, rows", r"limit|bound|row|R-Migrate", None),
    ("regions, owners, homes, `new[c] (e)`, `within`",
     r"owner|region|home|`new\[c\] \(e\)`|`within`|allocator|`Alloc`|`Gen\[",
     None),
    ("prelude types, effects and handlers (`Bytes`, `Slice`, `Io`, …)",
     r"^`(?:Slice|Bytes|Ptr|Fd|Mem|Simd|Mask|Slots|char)` type$|prelude|`Mem`|`Layout`", None),
    ("literals and fixed-width integers",
     r"literal|inline array|^`[iu](?:8|16|32|64|size)` type$", None),
    ("`replace()` and other built-in calls", r"^`[a-z_]+\(\)`$|arity|with capabilities|capabilities$", None),
    ("declared origins `&{…}`, `heap` in an op parameter", r"declared origin|`heap` in an op", None),
    ("`unsafe`, `extern`, `canon`, reflection, `comptime`",
     r"`unsafe`|`extern`|canon|reflect|comptime|`shield`", None),
]


def class_of(reason):
    for name, pat, _ in CLASSES:
        if re.search(pat, reason):
            return name
    return "other"


def digest(path):
    return hashlib.sha256(pathlib.Path(path).read_bytes()).hexdigest()


def jobs():
    return int(os.environ.get("WEIR_TEST_JOBS") or len(os.sched_getaffinity(0)))


def decisions():
    """{n: (title, text)} over docs/decisions.md and docs/decisions/*.md, first occurrence."""
    out = {}
    for f in [ROOT / "docs/decisions.md", *sorted((ROOT / "docs/decisions").glob("*.md"))]:
        lines = f.read_text().splitlines()
        heads = [(i, m) for i, l in enumerate(lines) if (m := TITLE.match(l))]
        for k, (i, m) in enumerate(heads):
            j = heads[k + 1][0] if k + 1 < len(heads) else len(lines)
            out.setdefault(int(m.group(1)), (m.group(2), "\n".join(lines[i:j])))
    return out


def witnesses(text, corpus):
    """The reject cases and witness programs a decision's text names (module docstring)."""
    cases = sorted({c for c in CASE.findall(text) if c in corpus and corpus[c].parent.name == "reject"})
    toks, files, dirs = set(TOKEN.findall(text)), set(), set()
    stop = {ROOT / "spikes", pathlib.Path("/var/tmp")}
    for m in WPATH.findall(text):
        m = m.rstrip(".,;:)")
        p = pathlib.Path(m) if m.startswith("/") else ROOT / m
        while not p.exists() and p not in stop and p != p.parent:
            p = p.parent
        if p in stop:
            continue
        if p.is_file() and p.suffix in (".w", ".weir"):
            files.add(p)
            dirs.add(p.parent)
        elif p.is_dir():
            dirs.add(p)
    for d in dirs:
        progs = [f for f in d.rglob("*") if f.suffix in (".w", ".weir") and f.is_file()]
        hit = [f for f in progs if f.name in toks or f.stem in toks]
        files.update(hit)
        if not hit and not any(f.parent == d for f in files):
            direct = [f for f in progs if f.parent == d]
            if len(direct) <= 30:
                files.update(direct)
    probes = set(PROBE.findall(text))
    for audit, d in AUDITS.items():
        if audit in text and probes:
            files.update(f for f in (ROOT / d).glob("*.w") if f.stem.split("-")[0] in probes)
    return cases, sorted(str(f) for f in files)


def holes(corpus, matdir):
    known = collections.defaultdict(list)
    for line in open(ROOT / "tests/matrices/known-holes.txt"):
        f = line.split("#", 1)[0].split()
        if f:
            known[int(f[2])].append(str(matdir / f[0] / f[1]))
    out = []
    for n, (title, text) in sorted(decisions().items()):
        if n < FROM or NOT_HOLE.search(title):
            continue
        if not (HOLE_TAG.search(title) or OTHER_HOLE.search(title)):
            continue
        cases, files = witnesses(text, corpus)
        head = title.split(" (")[0]
        out.append({
            "n": n, "title": head, "loan": "R-Loan" in title, "loan_head": "R-Loan" in head,
            "brief": "(hole" in title and "found by" in title,
            "cases": cases, "files": files + known.get(n, []),
        })
    return out


def kernel(path, export):
    r = subprocess.run([WEIR, "kernel", path], capture_output=True, text=True)
    if r.returncode == 0:
        pathlib.Path(export).write_text(r.stdout)
        return {"status": "inside"}
    if r.returncode == 2:
        why = r.stderr.strip().splitlines()[0] if r.stderr.strip() else ""
        why = re.sub(r"^outside the fragment: ", "", why)
        why = re.sub(r" at line \d+$", "", why)
        why = re.sub(r" in the prelude$", "", why)
        return {"status": "outside", "why": why}
    if r.returncode == 1:
        return {"status": "parse"}
    return {"status": "fail", "why": f"exit {r.returncode}: {r.stderr.strip()[:200]}"}


def judge(paths):
    """model/judge.sh's records for `paths`, keyed by path."""
    env = dict(os.environ, weir=WEIR, kw=str(KW), jobs=str(jobs()))
    script = f'source "{ROOT}/model/judge.sh"; tr "\\n" "\\0" | judge_files'
    r = subprocess.run(["bash", "-c", script], input="\n".join(paths), capture_output=True,
                       text=True, env=env, check=True)
    out = {}
    for line in r.stdout.splitlines():
        f = line.split("\x1f")
        if f[0] == "IN":
            proofs = dict(lv.split("=", 1) for lv in f[5].split())
            out[f[1]] = {"weir": f[2], "kw": f[3], "exact": f[4] == "1", "proofs": proofs,
                         "run": f[6], "want": f[8], "got": f[9]}
        else:
            out[f[1]] = {"judge": f[0], "why": f[2] if len(f) > 2 else ""}
    return out


def refinement(expdir):
    """{export stem: (fragB, declB on the tree's codeS1)} by FragCount.lean's own definitions."""
    src = (ROOT / "model/scripts/FragCount.lean").read_text()
    lean = src[: src.index("def main")] + '''def main (args : List String) : IO UInt32 := do
  let some dir := args.head? | return 2
  for e in (← (System.FilePath.mk dir).readDir) do
    if e.fileName.endsWith ".json" then
      match Lean.Json.parse (← IO.FS.readFile e.path) >>= Lean.fromJson? (α := Program) with
      | .ok p => IO.println s!"{e.fileName}\\t{fragB p}\\t{fragB p && declB {} p true}"
      | .error err => IO.eprintln s!"{e.fileName}: cannot decode: {err}"; return 2
  return 0
'''
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as fh:
        fh.write(lean)
    env = dict(os.environ, PATH=f"{pathlib.Path.home()}/.elan/bin:{os.environ['PATH']}")
    r = subprocess.run(["lake", "env", "lean", "--run", fh.name, str(expdir)], cwd=ROOT / "model",
                       capture_output=True, text=True, env=env)
    os.unlink(fh.name)
    if r.returncode:
        sys.exit(f"kernel_reach: FragCount run failed: {r.stderr}")
    out = {}
    for line in r.stdout.splitlines():
        name, frag, decl = line.split("\t")
        out[name[: -len(".json")]] = (frag == "true", decl == "true")
    return out


def run(out):
    out = pathlib.Path(out).resolve()
    matdir, expdir = out / "matrices", out / "exports"
    expdir.mkdir(parents=True, exist_ok=True)
    if not matdir.exists():
        subprocess.run([sys.executable, str(ROOT / "scripts/matrices.py"), "emit", str(matdir)],
                       check=True, stdout=subprocess.DEVNULL)
    corpus = {p.stem: p for p in (ROOT / "tests/corpus").glob("*/*.w")}
    hs = holes(corpus, matdir)
    progs = {}
    for p in sorted(corpus.values()):
        progs[str(p)] = {"set": "corpus", "kind": p.parent.name,
                         "rules": sorted({m.group(1) for l in p.read_text().splitlines()
                                          if (m := ERROR.match(l))})}
    for d in sorted(matdir.iterdir()):
        for p in sorted(d.iterdir()):
            progs[str(p)] = {"set": "matrix", "matrix": d.name}
    for h in hs:
        for c in h["cases"]:
            progs[str(corpus[c])]["hole"] = True
        for f in h["files"]:
            progs.setdefault(f, {"set": "witness"})["hole"] = True
    keys = sorted(progs)
    stem = {k: re.sub(r"[^A-Za-z0-9_.-]", "_", os.path.relpath(k, "/")) for k in keys}
    # Records of an earlier run in <out> are kept for a program whose text, and both binaries, are
    # unchanged (and whose export is still there when it was inside).
    bins = {"weir": digest(WEIR), "kw": digest(KW)}
    old = {}
    if (out / "reach.json").exists():
        prev = json.loads((out / "reach.json").read_text())
        if prev.get("binaries") == bins:
            old = prev["programs"]
    fresh = []
    for k in keys:
        progs[k]["sha"] = digest(k) if os.path.exists(k) else None
        o = old.get(k)
        if (o and o.get("sha") == progs[k]["sha"] and "status" in o and
                (o["status"] != "inside" or (expdir / (stem[k] + ".json")).exists())):
            progs[k].update({f: v for f, v in o.items() if f not in progs[k] and f != "hole"})
        else:
            fresh.append(k)
    with ThreadPoolExecutor(jobs()) as ex:
        for k, r in zip(fresh, ex.map(lambda k: kernel(k, expdir / (stem[k] + ".json")) if
                                      os.path.exists(k) else {"status": "missing"}, fresh)):
            progs[k].update(r)
    for k, r in judge([k for k in fresh if progs[k]["status"] == "inside"]).items():
        progs[k].update(r)
    inside = [k for k in keys if progs[k]["status"] == "inside"]
    frag = refinement(expdir)
    for k in inside:
        progs[k]["fragW4R"], progs[k]["refine"] = frag[stem[k]]
    head = subprocess.run(["git", "-C", str(ROOT), "rev-parse", "--short=9", "HEAD"],
                          capture_output=True, text=True).stdout.strip()
    data = {"commit": head, "binaries": bins, "holes": hs, "programs": progs}
    (out / "reach.json").write_text(json.dumps(data, indent=0, sort_keys=True))
    report(out)


# ---------------------------------------------------------------------------- report

def rel(k):
    return os.path.relpath(k, ROOT) if k.startswith(str(ROOT)) else k


def w23(r):
    return any(r.get("proofs", {}).get(l, "outside") != "outside" for l in ("W₂", "W₃"))


def cells(rs):
    """inside, kw's set equal to weir's, W₂∪W₃, FragW4R ∧ DeclW3 over records `rs`."""
    ins = [r for r in rs if r["status"] == "inside"]
    return (len(ins), sum(r.get("exact", False) for r in ins), sum(w23(r) for r in ins),
            sum(r.get("refine", False) for r in ins))


def top(c, k=3):
    return "; ".join(f"{w} ({n})" for w, n in c.most_common(k))


def stuck(r):
    """kw accepts the program and its own run reaches a violation or an ill-formed state."""
    return (r["status"] == "inside" and r.get("kw") == "accepts" and
            re.match(r"violation|ill-formed", r.get("run", "")) is not None)


def pct(a, b):
    return f"{100 * a / b:.0f}%" if b else "–"


def report(out):
    data = json.loads((pathlib.Path(out) / "reach.json").read_text())
    P, hs = data["programs"], data["holes"]
    for k, r in P.items():
        if r["status"] in ("inside", "outside"):
            src = re.sub(r"//[^\n]*", "", pathlib.Path(k).read_text(errors="replace"))
            r["features"] = {f for f, test in FEATURES.items() if test(src)}
    wit = {h["n"]: [P[str(ROOT / f"tests/corpus/reject/{c}.w")] for c in h["cases"]] +
           [P[f] for f in h["files"]] for h in hs}
    print(f"Measured at `{data['commit']}`: `weir kernel` of `{rel(WEIR)}`, model/judge.sh with "
          f"`{rel(str(KW))}`, FragCount.lean's `fragB`/`declB`.\n")

    # Table 1: the hole decisions.
    print("### Table 1. Hole decisions from 6397 on, and their witnesses\n")
    print("`c` reject cases, `w` other witness programs; `inside` (of them with `&mut`); `kw =` kw's"
          " (rule, line) set equals weir's; `kw stuck`: kw accepts and its own run reaches a"
          " violation (the model mirrors a hole still open).\n")
    print("| decision | R-Loan | title (to its first parenthesis) | witnesses | inside (`&mut`) | kw = |"
          " kw stuck | W₂∪W₃ | FragW4R∧DeclW3 | first exclusions of those outside |")
    print("|---|---|---|---|---|---|---|---|---|---|")
    tot = collections.Counter()
    for h in hs:
        ws = wit[h["n"]]
        ins, ex, w, rf = cells(ws)
        mut = sum(r["status"] == "inside" and "&mut" in r["features"] for r in ws)
        st = sum(map(stuck, ws))
        outs = collections.Counter(r["why"] for r in ws if r["status"] == "outside")
        miss = sum(r["status"] not in ("inside", "outside") for r in ws)
        title = h["title"].replace("|", "\\|")
        title = title if len(title) <= 90 else title[:87] + "…"
        lo = "title" if h["loan_head"] else ("tag" if h["loan"] else "")
        wtxt = f"{len(h['cases'])} c, {len(h['files'])} w" + (f", {miss} unread" if miss else "")
        print(f"| {h['n']} | {lo} | {title} | {wtxt} | {ins} ({mut}) | {ex} | {st} | {w} | {rf} |"
              f" {top(outs)} |")
        for sel in ("all", "brief", "loan"):
            if sel != "all" and not h[sel]:
                continue
            tot[sel, "holes"] += 1
            tot[sel, "none"] += not ws
            tot[sel, "inside"] += ins > 0
            tot[sel, "exact"] += ex > 0
            tot[sel, "W23"] += w > 0
            tot[sel, "refine"] += rf > 0
            tot[sel, "stuck"] += st > 0
            tot[sel, "outside"] += bool(ws) and ins == 0
    print()
    print("| decisions | count | no witness resolved | a witness inside | kw = on one | kw stuck on one |"
          " one in W₂∪W₃ | one in FragW4R∧DeclW3 | every witness outside |")
    print("|---|---|---|---|---|---|---|---|---|")
    for sel, name in (("all", "every hole decision"), ("brief", "title says `(hole` and `found by`"),
                      ("loan", "title names R-Loan")):
        n = tot[sel, "holes"]
        print(f"| {name} | {n} | {tot[sel, 'none']} | {tot[sel, 'inside']} ({pct(tot[sel, 'inside'], n)}) | "
              f"{tot[sel, 'exact']} | {tot[sel, 'stuck']} | {tot[sel, 'W23']} | {tot[sel, 'refine']} | "
              f"{tot[sel, 'outside']} ({pct(tot[sel, 'outside'], n)}) |")
    print()
    print("Decisions with a witness inside, by the constructs their inside witnesses' text shows of"
          " those that keep a program inside Kernel W off every proved fragment (`FEATURES`' last"
          " five): a decision counts under each construct one of its inside witnesses shows, and in"
          " the last two columns when one witness shows no other of the five.\n")
    print("| decisions | with a witness inside | " + " | ".join(INSIDE_FEATURES) +
          " | `&mut` alone | `&mut` and struct fields alone |")
    print("|---|---|" + "---|" * (len(INSIDE_FEATURES) + 2))
    for sel, name in (("all", "every hole decision"), ("loan", "title names R-Loan")):
        insideh = [h for h in hs if (sel == "all" or h[sel])
                   and any(r["status"] == "inside" for r in wit[h["n"]])]
        fc = collections.Counter()
        for h in insideh:
            fs = [r["features"] & set(INSIDE_FEATURES) for r in wit[h["n"]] if r["status"] == "inside"]
            for f in set().union(*fs):
                fc[f] += 1
            fc["mut"] += any(f == {"&mut"} for f in fs)
            fc["mutfld"] += any(f and f <= {"&mut", "struct with fields"} for f in fs)
        print(f"| {name} | {len(insideh)} | " + " | ".join(str(fc[f]) for f in INSIDE_FEATURES) +
              f" | {fc['mut']} | {fc['mutfld']} |")
    print()

    # Table 2: the corpus by rule.
    print("### Table 2. The corpus by rule (a reject case counts once under each rule its"
          " `//~ ERROR` lines name)\n")
    print("| rule | cases | inside | kw = | W₂∪W₃ | FragW4R∧DeclW3 | outside: top first exclusions |")
    print("|---|---|---|---|---|---|---|")
    by = collections.defaultdict(list)
    allc = [r for r in P.values() if r["set"] == "corpus"]
    for r in allc:
        if r["kind"] == "accept":
            by["(accept cases)"].append(r)
        for rule in r.get("rules", []):
            by[rule].append(r)
    for rule, rs in sorted(by.items(), key=lambda kv: (-len(kv[1]), kv[0])) + [("**all cases**", allc)]:
        ins, ex, w, rf = cells(rs)
        outs = collections.Counter(r["why"] for r in rs if r["status"] == "outside")
        print(f"| {rule} | {len(rs)} | {ins} ({pct(ins, len(rs))}) | {ex} | {w} | {rf} | {top(outs)} |")
    print()

    # Table 3: the matrices, the disagreements inside, and the histogram of first exclusions.
    print("### Table 3. The route matrices, and the first excluding construct over every program"
          " outside\n")
    mats = collections.defaultdict(list)
    for r in P.values():
        if r["set"] == "matrix":
            mats[r["matrix"]].append(r)
    allm = [r for rs in mats.values() for r in rs]
    print("| matrix | programs | inside | kw = | W₂∪W₃ | FragW4R∧DeclW3 | outside: top first exclusions |")
    print("|---|---|---|---|---|---|---|")
    for m, rs in sorted(mats.items()) + [("**all matrices**", allm)]:
        ins, ex, w, rf = cells(rs)
        outs = collections.Counter(r["why"] for r in rs if r["status"] == "outside")
        print(f"| {m} | {len(rs)} | {ins} | {ex} | {w} | {rf} | {top(outs)} |")
    print()
    print("Inside Kernel W, kw's (rule, line) set against weir's (`weir`→`kw` verdicts; the most"
          " frequent pair of sets):\n")
    print("| programs | count | inside | kw ≠ weir | rejects→accepts | accepts→rejects | sets only |"
          " kw accepts, its run stuck | most frequent (weir set → kw set) |")
    print("|---|---|---|---|---|---|---|---|---|")
    groups = [("corpus", allc), ("hole witnesses", [r for r in P.values() if r.get("hole")])]
    groups += [(m, rs) for m, rs in sorted(mats.items())]
    for name, rs in groups:
        ins = [r for r in rs if r["status"] == "inside"]
        bad = [r for r in ins if not r.get("exact", False)]
        if not ins:
            continue
        ra = sum(r.get("weir") == "rejects" and r.get("kw") == "accepts" for r in bad)
        ar = sum(r.get("weir") == "accepts" and r.get("kw") == "rejects" for r in bad)
        nstuck = sum(map(stuck, ins))
        pair = collections.Counter(f"{r.get('want')} → {r.get('got')}" for r in bad)
        print(f"| {name} | {len(rs)} | {len(ins)} | {len(bad)} | {ra} | {ar} | "
              f"{len(bad) - ra - ar} | {nstuck} | {top(pair, 1)} |")
    print()
    hc = collections.Counter(r["why"] for r in P.values() if r.get("hole") and r["status"] == "outside")
    cc = collections.Counter(r["why"] for r in allc if r["status"] == "outside")
    mc = collections.Counter(r["why"] for r in allm if r["status"] == "outside")
    shown = [w for w, _ in (cc + mc + hc).most_common(40)]
    print("| first exclusion (`weir kernel`) | hole witnesses | corpus cases | matrix programs |")
    print("|---|---|---|---|")
    for why in shown:
        print(f"| {why} | {hc[why]} | {cc[why]} | {mc[why]} |")
    rest = [sum(c.values()) - sum(c[w] for w in shown) for c in (hc, cc, mc)]
    print(f"| *(other)* | {rest[0]} | {rest[1]} | {rest[2]} |")
    print(f"| **outside, total** | {sum(hc.values())} | {sum(cc.values())} | {sum(mc.values())} |\n")

    # Table 4: construct classes.
    print("### Table 4. What each construct keeps outside, and what it would bring in\n")
    print("(a) Outside Kernel W, by the class of the first exclusion. *Holes*: decisions with no"
          " witness inside and one whose first exclusion is in the class; *sole*: every outside"
          " witness's is; *alone*: a witness whose first exclusion is in the class and whose text"
          " shows no other construct of the first six `FEATURES`, the upper estimate of what"
          " admitting the class alone brings in (a construct no `FEATURES` entry names can still"
          " keep it out). Programs: first exclusion in the class (alone).\n")
    print("| class | holes (sole, alone) | R-Loan holes (sole, alone) | hole witnesses |"
          " corpus cases (alone) | matrix programs (alone) |"
          " outside programs whose text shows it: corpus / matrices |")
    print("|---|---|---|---|---|---|---|")
    feat = {name: f for name, _, f in CLASSES}

    def alone(r, c):
        f = feat.get(c)
        other = set(OUTSIDE_FEATURES) - ({f} if f else set())
        return not (r["features"] & other)

    dec, sole, solo = collections.Counter(), collections.Counter(), collections.Counter()
    for h in hs:
        ws = wit[h["n"]]
        if not ws or any(r["status"] == "inside" for r in ws):
            continue
        outw = [r for r in ws if r["status"] == "outside"]
        cl = {class_of(r["why"]) for r in outw}
        for loan in {False, h["loan"]}:
            for c in cl:
                dec[c, loan] += 1
                solo[c, loan] += any(class_of(r["why"]) == c and alone(r, c) for r in outw)
            if len(cl) == 1:
                sole[next(iter(cl)), loan] += 1
    outsideP = [r for r in P.values() if r["status"] == "outside"]
    hw = collections.Counter(class_of(r["why"]) for r in outsideP if r.get("hole"))
    cw, ca, mw, ma = (collections.Counter() for _ in range(4))
    for r in outsideP:
        c = class_of(r["why"])
        if r["set"] == "corpus":
            cw[c] += 1
            ca[c] += alone(r, c)
        elif r["set"] == "matrix":
            mw[c] += 1
            ma[c] += alone(r, c)
    for c in [n for n, _, _ in CLASSES] + ["other"]:
        f = feat.get(c)
        shows = ""
        if f:
            a = sum(f in r["features"] for r in outsideP if r["set"] == "corpus")
            b = sum(f in r["features"] for r in outsideP if r["set"] == "matrix")
            shows = f"{a} / {b}"
        print(f"| {c} | {dec[c, False]} ({sole[c, False]}, {solo[c, False]}) | "
              f"{dec[c, True]} ({sole[c, True]}, {solo[c, True]}) | {hw[c]} | "
              f"{cw[c]} ({ca[c]}) | {mw[c]} ({ma[c]}) | {shows} |")
    print()
    print("(b) Inside Kernel W but outside every proved fragment: programs inside whose text shows"
          " the construct, kw's disagreements among them, and how many lie in FragW4R∧DeclW3.\n")
    print("| construct | hole decisions with such a witness inside | corpus inside (kw ≠) |"
          " matrices inside (kw ≠) | in FragW4R∧DeclW3 |")
    print("|---|---|---|---|---|")
    insideP = [r for r in P.values() if r["status"] == "inside"]
    for f in INSIDE_FEATURES:
        hd = sum(any(r["status"] == "inside" and f in r["features"] for r in wit[h["n"]]) for h in hs)
        ci = [r for r in insideP if r["set"] == "corpus" and f in r["features"]]
        mi = [r for r in insideP if r["set"] == "matrix" and f in r["features"]]
        rf = sum(r.get("refine", False) for r in insideP if f in r["features"])
        print(f"| {f} | {hd} | {len(ci)} ({sum(not r.get('exact') for r in ci)}) | "
              f"{len(mi)} ({sum(not r.get('exact') for r in mi)}) | {rf} |")
    print()

    # Appendix: each hole decision's witnesses.
    print("### Appendix. Each hole decision's witnesses\n")
    print("`in` inside Kernel W (`=` kw's set equals weir's, `≠` not; `R` in FragW4R∧DeclW3), "
          "`out: <first exclusion>`.\n")

    def mark(r):
        if r["status"] == "inside":
            return "in " + ("=" if r.get("exact") else "≠") + (" R" if r.get("refine") else "")
        if r["status"] == "outside":
            return "out: " + r["why"]
        return r["status"]

    for h in hs:
        items = [(c, P[str(ROOT / f"tests/corpus/reject/{c}.w")]) for c in h["cases"]]
        items += [(f"matrix {P[f]['matrix']}: {os.path.basename(f)}" if P[f]["set"] == "matrix"
                   else rel(f), P[f]) for f in h["files"]]
        body = "; ".join(f"`{n}` {mark(r)}" for n, r in items) or "none resolved"
        print(f"- {h['n']}: {body}")


# ---------------------------------------------------------------------------- mut

MUT_SLICES = ["S2b", "+ let r = &mut x", "+ operands, parameters", "+ results", "+ fields"]


def mut(out):
    """The `&mut` sub-slices' reach (research/kernel-reach.md §8, round r8100): every program's
    export (no judging), then FragCount.lean `--table`: per slice, check₂'s widened syntactic
    fragment and the widened refinement fragment. `MUT_SAMPLE=N` takes every program's N-th."""
    out = pathlib.Path(out).resolve()
    matdir, expdir = out / "matrices", out / "exports"
    expdir.mkdir(parents=True, exist_ok=True)
    if not matdir.exists():
        subprocess.run([sys.executable, str(ROOT / "scripts/matrices.py"), "emit", str(matdir)],
                       check=True, stdout=subprocess.DEVNULL)
    corpus = {p.stem: p for p in (ROOT / "tests/corpus").glob("*/*.w")}
    hs = holes(corpus, matdir)
    progs = {str(p): ("corpus-" + p.parent.name) for p in corpus.values()}
    for d in sorted(matdir.iterdir()):
        for p in sorted(d.iterdir()):
            progs[str(p)] = "matrix"
    wit = {}
    for h in hs:
        for f in [str(corpus[c]) for c in h["cases"]] + h["files"]:
            progs.setdefault(f, "witness")
            wit.setdefault(f, []).append(h["n"])
    keys = sorted(progs)
    step = int(os.environ.get("MUT_SAMPLE", "1"))
    keys = keys[::step]
    stem = {k: re.sub(r"[^A-Za-z0-9_.-]", "_", os.path.relpath(k, "/")) for k in keys}
    status = {}
    with ThreadPoolExecutor(jobs()) as ex:
        for k, r in zip(keys, ex.map(lambda k: kernel(k, expdir / (stem[k] + ".json")) if
                                     os.path.exists(k) else {"status": "missing"}, keys)):
            status[k] = r["status"]
    env = dict(os.environ, PATH=f"{pathlib.Path.home()}/.elan/bin:{os.environ['PATH']}")
    r = subprocess.run(["lake", "env", "lean", "--run", "scripts/FragCount.lean", str(expdir),
                        "--table"], cwd=ROOT / "model", capture_output=True, text=True, env=env)
    if r.returncode:
        sys.exit(f"kernel_reach: FragCount --table failed: {r.stderr}")
    row = {}
    for line in r.stdout.splitlines():
        name, base, um, cols = line.split("\t")
        row[name[: -len(".json")]] = (base, um == "true", cols.split())
    inside = [k for k in keys if status[k] == "inside" and stem[k] in row]
    print(f"programs {len(keys)}, inside Kernel W {len(inside)} "
          f"(corpus {sum(progs[k].startswith('corpus') for k in inside)}, "
          f"matrix {sum(progs[k] == 'matrix' for k in inside)}, "
          f"witness files {sum(progs[k] == 'witness' for k in inside)})")
    pops = ["corpus-accept", "corpus-reject", "matrix", "witness"]
    print("| slice | level | " + " | ".join(pops) + " | hole decisions | of which usesMut: "
          + " | ".join(pops) + " | hole decisions |")
    print("|---|---|" + "---|" * (2 * len(pops) + 2))
    for i, name in enumerate(MUT_SLICES):
        for lv, label in ((0, "check₂ Frag"), (1, "FragW4R∧DeclW3")):
            sel = [k for k in inside if row[stem[k]][2][i][lv] == "1"]
            sm = [k for k in sel if row[stem[k]][1]]
            def cnt(ks):
                c = [str(sum(progs[k] == p or (p == "witness" and k in wit) for k in ks))
                     for p in pops]
                return c + [str(len({n for k in ks for n in wit.get(k, [])}))]
            print(f"| {name} | {label} | " + " | ".join(cnt(sel)) + " | " + " | ".join(cnt(sm))
                  + " |")
    base = [k for k in inside if row[stem[k]][0][0] == "1"]
    print(f"\nbase: Frag {len(base)} (usesMut {sum(row[stem[k]][1] for k in base)}); "
          f"FragW4R∧DeclW3 {sum(row[stem[k]][0][1] == '1' for k in inside)}")
    for i, name in enumerate(MUT_SLICES):
        hits = sorted({n for k in inside if row[stem[k]][1] and row[stem[k]][2][i][0] == "1"
                       for n in wit.get(k, [])})
        print(f"hole decisions with a usesMut witness in check₂'s widened Frag [{name}]: {hits}")


if __name__ == "__main__":
    cmds = {"run": run, "report": report, "mut": mut}
    if len(sys.argv) != 3 or sys.argv[1] not in cmds:
        sys.exit(__doc__)
    cmds[sys.argv[1]](sys.argv[2])
