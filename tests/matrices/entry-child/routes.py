#!/usr/bin/env python3
"""Rule 42's route matrix for decision 7250 (`just mutate-set`, WEIR_MUT_SEED=1, mutant 61180 of
R-loan-handle-rc-callback-holder-write): code a unit hands on or starts later writes through an
`&mut` it reaches through what the unit received, and something reads through that afterwards.

Subject rules: R-Dyn R-Escape R-Loan R-Migrate R-Par R-Spawn W-Type

usage: routes.py --emit DIR (writes `DIR/entry-child-<row>.w`). `just matrices entry-child` checks every program
and runs the monitors over the accepted ones (scripts/matrices.py, tests/matrices/list.txt); the results history
lives in spikes/r7100-entry/child/.

Dimensions (every valid combination is one program):
  runner  who runs the write: a closure called by name (`byname`), a closure handed to a callee
          that calls it (`handed`), a task of a two-worker executor (`task2`, with a sibling task
          for the `sibling` read), a `held` task its executor's clause runs (`task`), a
          `par` branch (in a `shared cross` handler's clause), a `dyn` box called (`dyn`), a
          callback argument of an op whose clause calls it (`opcb`). The `Spawn` stack's runners
          are gone (decision 13272): `Nursery` `spawn`/`spawn_local` children retired with
          same-thread children, the `NurseryOn` child ported to `task2`
  nest    the write itself (`1`) or in a closure the runner's code makes and calls (`2`: a
          capture of a capture)
  shape   what the unit receives and the write goes through: `&Rc[heap] S2` (`Rc`), `&Ref[r] S2`
          (`Ref`), `&Gen[r] S2` (`Gen`), `&mut S2` (`mS`), `&mut &mut Int` (`mm`), a by-value
          holder `SR { h: &Rc[heap] S2 }` (`vRc`), `& &Rc[heap] S2` (`sRc`), `&mut &Rc[heap] S2`
          (`mRc`)
  read    where it is read after the write may have run: in the unit after the runner (after the
          `with` for a child; through a borrow taken before it for the `&mut` shapes), in the
          caller after the unit returns (through a borrow the caller held across the call), in
          a sibling child spawned after the writer (child runners); and the control `before`,
          read before the runner and nothing after (what is refused there is precision lost)
  unit    what receives the value: a function (`fn`), a closure handed on (`closure`), an op
          clause's parameter (`clause`), a handler field `self.h` in a clause (`clause-self`) and
          in `finally` (`finally`); no handler unit receives a `Ref` or `Gen` (see `REGION`)

Program name `unit--runner--nest--read--shape`."""
import itertools, os, sys

S2 = "struct S2: forget { r: &mut Int }"
SR = "struct SR: forget { h: &Rc[heap] S2 }"

# name: (decls, type, setup, arg, teardown, borrow(X) or None, write(X), read(X), caps,
#        (caller's borrow held across the call, caller's read))
RC_CALLER = ("let cb = &b;", "*(*cb).r")
SHAPES = {
    "Rc": ([S2], "&Rc[heap] S2", "let n = 0; let b = rc[al](S2 { r: &mut n });", "&b",
           "destroy b;", None, "*(*X).r = 5", "*(*X).r", (), RC_CALLER),
    "Ref": ([S2], "&Ref[R] S2",
            "let n = 0; let ar = arena[al](); let b = alloc_ref(ar, S2 { r: &mut n });", "&b",
            "", None, "*(*X).r = 5", "*(*X).r", (), RC_CALLER),
    "Gen": ([S2], "&Gen[R] S2",
            "let n = 0; let pl = pool[al](); let b = gen_new(pl, S2 { r: &mut n });", "&b",
            "destroy pl;", None, "*(*[pn] *X).r = 5", "*(*[pn] *X).r", ("pn: Panic",),
            ("let cb = &b;", "*(*[pn] *cb).r")),
    "mS": ([S2], "&mut S2", "let n = 0; let s2 = S2 { r: &mut n };", "&mut s2", "",
           "&(*X).r", "*(*X).r = 5", "**Y", (), ("", "*s2.r")),
    "mm": ([], "&mut &mut Int", "let n = 0; let m = &mut n;", "&mut m", "",
           "&*X", "**X = 5", "**Y", (), ("", "*m")),
    "vRc": ([S2, SR], "SR", "let n = 0; let b = rc[al](S2 { r: &mut n });", "SR { h: &b }",
            "destroy b;", None, "*(*X.h).r = 5", "*(*X.h).r", (), RC_CALLER),
    "sRc": ([S2], "& &Rc[heap] S2",
            "let n = 0; let b = rc[al](S2 { r: &mut n }); let rb = &b;", "&rb", "destroy b;",
            None, "*(**X).r = 5", "*(**X).r", (), RC_CALLER),
    "mRc": ([S2], "&mut &Rc[heap] S2",
            "let n = 0; let b = rc[al](S2 { r: &mut n }); let rb = &b;", "&mut rb",
            "destroy b;", None, "*(**X).r = 5", "*(**X).r", (), ("", "*(*rb).r")),
}
# A `Ref`'s or `Gen`'s region is the arena's or pool's, not the ambient one an `Alloc` argument
# fixes (R-Home): a function and `app` take it as a region parameter `r`, the closure literal in
# `main` names it. A handler's signatures name only `_` or `heap` (W-Name), so no handler unit
# receives one.
REGION = {"Ref": "ar", "Gen": "pl"}

RUNNERS = ["byname", "handed", "task2", "task", "par", "dyn", "opcb"]
# Runners that take a sibling task for the `sibling` read.
CHILDREN = {"task2"}
NESTS = [1, 2]
READS = ["unit", "caller", "sibling", "before"]
UNITS = ["fn", "closure", "clause", "clause-self", "finally"]

HELPERS = """fn run0(g: fn() -> Unit) -> Unit { g() }
effect Exec { tail op spawn(f: held fn() -> Unit) -> Unit; }
handler Pool(s: Slots[Unit, once]) for Exec shared strict cross {
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        loop {
            if slot_next(self.s) { let k = slot_take(self.s); resume k(()); slot_done(self.s) } else { break }
        };
        slot_drop(self.s)
    }
}
effect Run { tail op run(g: fn() -> Unit) -> Unit; }
handler RunH for Run { tail run(g: fn() -> Unit) { g() } }
handler Pool2[th: Threads](s: Slots[Unit, once]) for Exec shared strict cross {
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        par[th] i in 0..2 {
            loop {
                if slot_next(self.s) { let k = slot_take(self.s); resume k(()); slot_done(self.s) } else { break }
            }
        };
        slot_drop(self.s)
    }
}
"""


def runner(kind, w, sibling):
    """The statements running write `w` (a `Unit` statement) by `kind`; with `sibling`, a child
    spawned after the writer runs that statement."""
    lam = f"|| -> Unit {{ {w} }}"
    if kind == "byname":
        return f"let g = {lam}; g();"
    if kind == "handed":
        return f"run0({lam});"
    if kind == "task2":
        sib = f" ex.spawn(|| -> Unit {{ {sibling} }});" if sibling else ""
        return f"with ex = Pool2[th](slots[al]()) {{ ex.spawn({lam});{sib} () }};"
    if kind == "task":
        return f"with ex = Pool(slots[al]()) {{ ex.spawn({lam}) }};"
    if kind == "par":
        return f"par[th] i in 0..1 {{ {w} }};"
    if kind == "dyn":
        return f"let d = dyn[al] {lam}; d(); destroy[al] d;"
    if kind == "opcb":
        return f"with q = RunH() {{ q.run({lam}) }};"
    raise ValueError(kind)


def body(sh, kind, nest, read, x):
    """The unit's body over received value `x`, an `Int` expression's statements."""
    _, _, _, _, _, b, w, r, _, _ = sh
    sub = lambda s: s.replace("X", x)  # noqa: E731
    write = sub(w) + ";"
    if nest == 2:
        write = f"let k = || -> Unit {{ {write} }}; k();"
    pre = f"let y = {sub(b)}; " if b and read in ("unit", "before") else ""
    rd = (sub(r).replace("Y", "y") if b else sub(r))
    sibling = f"let z = {sub(r) if not b else sub(w.split(' =')[0])};" if read == "sibling" else None
    run = runner(kind, write, sibling)
    if read == "before":
        return f"{pre}let w0 = {rd}; {run} w0"
    tail = rd if read == "unit" else "0"
    return f"{pre}{run} {tail}"


def program(unit, kind, nest, read, sn, sh):
    decls, ty, setup, arg, td, _, _, _, caps, (cpre, cread) = sh
    if "[R]" in ty and unit not in ("fn", "closure"):
        return None
    if kind == "par" and unit in ("fn", "closure"):
        return None
    # The capabilities the unit's code names: an allocator for a task's slots and a `dyn` box,
    # `Panic` for a `Gen` deref, `Threads` for `par` and the two-worker executor.
    ucaps = ((["al: Alloc"] if kind in CHILDREN or kind in ("task", "dyn") else []) + list(caps)
             + (["th: Threads"] if kind in ("par", "task2") else []))
    mcaps = list(dict.fromkeys((["al: Alloc"] if "[al]" in setup else []) + ucaps))
    um = f"[{', '.join(ucaps)}]" if ucaps else ""
    uargs = "[" + ", ".join(c.split(":")[0] for c in ucaps) + "]" if ucaps else ""
    mm = f"[{', '.join(mcaps)}]" if mcaps else ""
    pre = "\n".join(dict.fromkeys(decls)) + "\n" + HELPERS
    after = f"let u = {cread}; " if read == "caller" else ""
    hold = cpre + " " if read == "caller" else ""
    main = lambda call: (f"fn main{mm}() -> Int {{ {setup} {hold}"  # noqa: E731
                         f"let v = {call}; {after}{td} v }}\n")
    gen = "<r: region>" if "[R]" in ty else ""
    gty, lty = ty.replace("[R]", "[r]"), ty.replace("[R]", f"[{REGION.get(sn)}]")
    # `par` is written in a `shared cross` handler's clause (R-Par).
    hk = " shared cross" if kind == "par" else ""
    if unit == "fn":
        return pre + f"fn f{gen}{um}(x: {gty}) -> Int {{ {body(sh, kind, nest, read, 'x')} }}\n" + main(
            f"f{uargs}({arg})")
    if unit == "closure":
        return (pre + f"fn app{gen}(g: fn({gty}) -> Int, x: {gty}) -> Int {{ g(x) }}\n"
                + main(f"app(|x: {lty}| -> Int {{ {body(sh, kind, nest, read, 'x')} }}, {arg})"))
    if unit == "clause":
        return (pre + f"effect Poke {{ tail op poke(x: {ty}) -> Int; }}\n"
                f"handler HP{um} for Poke{hk} {{ tail poke(x: {ty}) {{ "
                f"{body(sh, kind, nest, read, 'x')} }} }}\n"
                + main(f"with c = HP{uargs} {{ c.poke({arg}) }}"))
    if unit in ("clause-self", "finally"):
        bs = body(sh, kind, nest, read, "self.h")
        cl = ("tail poke() { 0 } finally { let z = { " + bs + " }; let hh = self.h; }"
              if unit == "finally" else "tail poke() { " + bs + " }")
        return (pre + "effect Poke { tail op poke() -> Int; }\n"
                f"handler HP{um}(mut h: {ty}) for Poke{hk} {{ {cl} }}\n"
                + main(f"with c = HP{uargs}({arg}) {{ c.poke() }}"))
    raise ValueError(unit)


def programs():
    progs = {}
    for unit, kind, nest, read, (sn, sh) in itertools.product(UNITS, RUNNERS, NESTS, READS,
                                                              SHAPES.items()):
        if read == "sibling" and kind not in CHILDREN:
            continue
        p = program(unit, kind, nest, read, sn, sh)
        if p is None:
            continue
        name = f"{unit}--{kind}--{nest}--{read}--{sn}"
        progs[name + ".w"] = p
    return progs


def main():
    if len(sys.argv) != 3 or sys.argv[1] != "--emit":
        sys.exit("usage: routes.py --emit DIR")
    os.makedirs(sys.argv[2], exist_ok=True)
    for n, s in programs().items():
        with open(os.path.join(sys.argv[2], f"entry-child-{n}"), "w") as fh:
            fh.write(s)


if __name__ == "__main__":
    main()
