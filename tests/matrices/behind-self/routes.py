#!/usr/bin/env python3
"""Route matrix of hole 7690: what code writing below a place may write past it, through the
`&mut`s held there (`behind_mut`, a call's `write_behind`; `value_writes`, code handed a value),
where the place is in the storage a unit holds its `&mut` in: handler state `self`, which holds
its fields but in a clause none of what they borrow, `*self` (decision 1460), and drop glue's
`self`. A write through `&mut self.m` landed nowhere when `self.m` was itself the `&mut`.

Subject rules: R-Escape R-Loan R-SharedState W-Type

usage: routes.py --emit DIR (writes DIR/behind-self-<row>.w); `just matrices behind-self` checks
every program and runs the monitors over the accepted ones (scripts/matrices.py,
tests/matrices/list.txt). Results history: spikes/r7600-behind/.

Program `<chain>-<unit>-<do>-<obs>.w`:
  chain   the type of the field (or parameter referent) holding the `&mut`, outermost step first,
          `.`-joined, ending at the `&mut Int` itself: `M` alone is `m: &mut Int` (length 1);
          above it any of `M` a second `&mut`, `S` `&`, `box` `Box[heap]`, `rc` `Rc[heap]`,
          `fld` a by-value struct `Fk: forget|destruct { f: … }`. Lengths 1 to 3 exhaustively,
          length 4 sampled (40 of 125, seed 7690). No `Ref`/`Gen`: handler state and drop glue
          name no region (as spikes/r7100-loan/depth/routes.py's `self` and `glue` units).
  unit    `clause` a tail clause of `handler HM(mut m: C)`; `sclause` the same with a `shared`
          receiver; `finally` the handler's `finally`; `glue` the drop glue of
          `struct SG: destruct { m: C }`; `fn` a function's parameter `x: &mut C`, writing
          through `*x` (the control: a function was refused).
  do      with R the unit's place of type C (`self.m`, `(*x)`) and E the `&mut Int` below it:
          `argw` `wr(&mut R)` (a callee writing `*E` through its `&mut C`); `holdw`
          `wh(Hd { m: &mut R })` (a holder handed by value); `clow` `run0(|| { *E = 5; })` (a
          closure capturing it handed on); `deepw` `w2(&mut R)` (a callee two calls down);
          `biw` `replace(&mut *E, 5)` (a built-in); `placew` `*E = 5`. Their read-only twins
          `argr` `holdr` `clor` `deepr` `bir` `placer` (the precision guard).
  obs     `shb` a shared reborrow `let s = &*E` before the do, `*s` read after; `caller` the
          caller holds `&*E` through its own value across the call and reads it after (only
          where the chain has a shared step above the `&mut`); `none` nothing (read-only twins).

The base `b431abf5a` accepted 195 rows a monitor fires on (spikes/r7600-behind/counts.txt: every
writer callee `argw`/`deepw` of a handler or glue unit, and glue's `holdw` at length 1).
"""
import itertools, os, random, sys

STEPS = ("M", "S", "box", "rc", "fld")
UNITS = ("clause", "sclause", "finally", "glue", "fn")
DOS = ("argw", "holdw", "clow", "deepw", "biw", "placew",
       "argr", "holdr", "clor", "deepr", "bir", "placer")
OBSS = ("shb", "caller", "none")


def chains():
    """Each chain is its steps above the final `M`, outermost first."""
    out = [c for n in (0, 1, 2) for c in itertools.product(STEPS, repeat=n)]
    four = list(itertools.product(STEPS, repeat=3))
    return out + random.Random(7690).sample(four, 40)


def name(chain):
    return ".".join(chain + ("M",))


def owns(chain):
    """Whether a value of the type `chain` (then `&mut Int`) builds needs `destroy`."""
    for s in chain:
        if s in ("rc", "box"):
            return True
        if s in ("S", "M"):
            return False
    return False


def types(chain):
    """The type of each suffix of `chain` (`tys[i]` is `chain[i:]`'s), and the struct
    declarations its `fld` steps need."""
    tys = ["&mut Int"]
    decls = []
    for k, s in enumerate(reversed(chain)):
        t = tys[-1]
        i = len(chain) - 1 - k
        if s == "M":
            t = f"&mut {t}"
        elif s == "S":
            t = f"& {t}" if t.startswith("&") else f"&{t}"
        elif s == "box":
            t = f"Box[heap] {t}"
        elif s == "rc":
            t = f"Rc[heap] {t}"
        elif s == "fld":
            kind = "destruct" if owns(chain[i + 1:]) else "forget"
            decls.append(f"struct F{i}: {kind} {{ f: {t} }}")
            t = f"F{i}"
        tys.append(t)
    return list(reversed(tys)), decls


def path(chain, root):
    """The place of the `&mut Int` below place `root` along `chain`."""
    e = root
    for s in chain:
        e = f"{e}.f" if s == "fld" else f"(*{e})"
    return e


def teardown(chain, v):
    """Statements destroying value `v` of type `chain` (then `&mut Int`), if it owns."""
    if not owns(chain):
        return ""
    lead = chain[:next((j for j, t in enumerate(chain) if t in ("S", "M")), len(chain))]
    return f"destroy[fr] {v};" if "box" in lead else f"destroy {v};"


def do_stmt(do, r, e):
    return {
        "argw": f"wr(&mut {r});", "argr": f"let t0 = rr(&mut {r});",
        "holdw": f"wh(Hd {{ m: &mut {r} }});", "holdr": f"let t0 = rh(Hd {{ m: &mut {r} }});",
        "clow": f"run0(|| -> Unit {{ *{e} = 5; }});",
        "clor": f"run0(|| -> Unit {{ let t1 = *{e}; }});",
        "deepw": f"w2(&mut {r});", "deepr": f"let t0 = r2(&mut {r});",
        "biw": f"let t9 = replace(&mut *{e}, 5);", "bir": f"let t8 = 0; let t9 = replace(&mut t8, *{e});",
        "placew": f"*{e} = 5;", "placer": f"let t1 = *{e};",
    }[do]


def program(chain, unit, do, obs):
    if obs == "none" and do.endswith("w"):
        return None
    if obs == "caller" and "S" not in chain:
        return None
    tys, decls = types(chain)
    c = tys[0]
    me = path(chain, "(*m)")
    head = (
        "".join(d + "\n" for d in decls)
        + f"struct Hd: forget {{ m: &mut {c} }}\n"
        + f"fn wr(m: &mut {c}) -> Unit {{ *{me} = 5 }}\n"
        + f"fn rr(m: &mut {c}) -> Int {{ *{me} }}\n"
        + f"fn w2(m: &mut {c}) -> Unit {{ wr(m) }}\n"
        + f"fn r2(m: &mut {c}) -> Int {{ rr(m) }}\n"
        + f"fn wh(h: Hd) -> Unit {{ wr(h.m) }}\n"
        + f"fn rh(h: Hd) -> Int {{ rr(h.m) }}\n"
        + "fn run0(g: fn() -> Unit) -> Unit { g() }\n"
    )

    def body(root):
        e = path(chain, root)
        st = do_stmt(do, root, e)
        shb = f"let s = &*{e};" if obs == "shb" else ""
        res = "*s" if obs == "shb" else "0"
        return f"{shb} {st} {res}"

    # main builds the value inside out: `v0` is the `&mut Int`, `vk` the value of the chain's
    # last k steps; the unit receives `top`, the whole chain's value (`&mut top` for `fn`).
    setup = ["let n = 0;", "let v0 = &mut n;"]
    kept = []
    for k, s in enumerate(reversed(chain)):
        i = len(chain) - 1 - k
        v = f"v{k}"
        if s in ("S", "M"):
            kept.append(k)
        built = {"S": f"&{v}", "M": f"&mut {v}", "rc": f"rc[al]({v})", "box": f"new[al] ({v})",
                 "fld": f"F{i} {{ f: {v} }}"}[s]
        setup.append(f"let v{k + 1} = {built};")
    m = len(chain)
    top = f"v{m}"
    # What main destroys: the owning values a borrow step keeps in main, and `top` for `fn`.
    tear = [teardown(chain[m - k:], f"v{k}") for k in reversed(kept)]
    owned_top = owns(chain) and unit != "fn"
    alloc = any(s in chain for s in ("rc", "box"))
    free = "box" in chain or owned_top
    mcaps = (["al: Alloc"] if alloc else []) + (["fr: Free"] if free else [])
    mc = f"[{', '.join(mcaps)}]" if mcaps else ""
    hold, cread, res = "", "", "v"
    if obs == "caller":
        hold = f"let cs = &*{path(chain, top)}; "
        cread, res = " let u = *cs;", "v +% u"
    if unit == "fn":
        tear.append(teardown(chain, top))

    def main(call):
        return (f"fn main{mc}() -> Int {{ {' '.join(setup)} {hold}let v = {call};{cread} "
                f"{' '.join(t for t in tear if t)} {res} }}\n")
    # A handler state owning its field destroys it in `finally`; drop glue destroys the fields
    # its body leaves.
    hcaps = "[fr: Free[heap]]" if owned_top else ""
    own_tear = "let a = self.m; destroy[fr] a;" if owned_top else ""
    if unit == "fn":
        return head + f"fn f(x: &mut {c}) -> Int {{ {body('(*x)')} }}\n" + main(f"f(&mut {top})")
    if unit in ("clause", "sclause", "finally"):
        attr = " shared" if unit == "sclause" else ""
        if unit == "finally":
            clause = "tail poke() { 0 }"
            fin = f" finally {{ let z = {{ {body('self.m')} }}; {own_tear} }}"
        else:
            clause = f"tail poke() {{ {body('self.m')} }}"
            fin = f" finally {{ {own_tear} }}" if own_tear else ""
        return (head + "effect Poke { tail op poke() -> Int; }\n"
                f"handler HM{hcaps}(mut m: {c}) for Poke{attr} {{ {clause}{fin} }}\n"
                + main(f"with c = HM{'[fr]' if hcaps else ''}({top}) {{ c.poke() }}"))
    if unit == "glue":
        return (head + f"struct SG: destruct {{ m: {c} }} drop{hcaps} "
                f"{{ let z = {{ {body('self.m')} }}; }}\n"
                + main(f"{{ let sg = SG {{ m: {top} }}; destroy{'[fr]' if hcaps else ''} sg; 0 }}"))
    raise ValueError(unit)


def programs():
    progs = {}
    for c in chains():
        for u, d, o in itertools.product(UNITS, DOS, OBSS):
            s = program(c, u, d, o)
            if s is not None:
                progs[f"{name(c)}-{u}-{d}-{o}.w"] = s
    return progs


def main():
    if len(sys.argv) != 3 or sys.argv[1] != "--emit":
        sys.exit("usage: routes.py --emit DIR")
    os.makedirs(sys.argv[2], exist_ok=True)
    for n, s in programs().items():
        with open(os.path.join(sys.argv[2], f"behind-self-{n}"), "w") as fh:
            fh.write(s)


if __name__ == "__main__":
    main()
