#!/usr/bin/env python3
"""Depth matrix of finding 7313 (decisions 7315-7316): the chain from a unit to the `&mut` it
reaches is a generated sequence of steps, so a walk that follows a fixed number of levels shows
as a hole one level past its limit.

Subject rules: R-Dyn R-Escape R-Loan R-RegionRef R-ShapeStable R-Store W-ClosureBorrow W-Type

usage: routes.py --emit DIR (writes DIR/depth-<row>.w); `just matrices depth` checks every program and runs the
monitors over the accepted ones (scripts/matrices.py, tests/matrices/list.txt). Results history:
spikes/r7100-loan/depth/.

Program `<chain>-<unit>-<do>-<obs>.w`:
  chain   the received type, outermost step first, each step `.`-joined: `S` `&`, `M` `&mut`
          (the first step is one of these: the unit receives a borrow), then any of `S`, `M`,
          `rc` `Rc[heap]`, `gen` `Gen[g]`, `ref` `Ref[r]`, `box` `Box[heap]`, `fld` a by-value
          struct `Fk: forget|destruct { f: … }`, `opt` an enum payload `Option<…>` (reached by
          `match &P { Some(y) => …, None => 0 }`), ending at `S2 { r: &mut Int }`. Lengths 1 to 3
          exhaustively (146 chains), length 4 sampled (48 of 1,024, seed 7100). A `fld` holding
          a `Ref`/`Gen` (a region-generic struct) is left out; units `self` and `glue` take heap
          chains only (no `Ref`/`Gen`: their regions and `Panic` are not in scope there).
  unit    `fn` a function's parameter `x`; `self` a handler field `mut h` in a tail clause;
          `glue` a `destruct` struct's field `h` in its drop glue; `handed` the do-statement in
          a closure capturing `x` handed to `run0`; `dyn` a `dyn` literal's parameter. A
          `Nursery` child's capture (`child`) is retired with same-thread children (decision 13272).
  do      with E the `&mut` at the end of the chain (`<path>.r`): `placew` `*E = 5`; `copyw`
          `let q = E; *q = 5`; `argw` `mzs1(E, 5)` (a writing callee); `holdw` `wh(Hd { m: E })`
          (a holder handed to a writer); `clow` `run0(|| { *E = 5; })` (a closure handed on
          writes); `parw` `ws(&mut <path>)`, the `S2` holding E handed `&mut` to a callee that
          writes through its `r` (it writes behind its argument's `&mut`, `behind_mut`;
          decision 7334). Their read-only twins `placer` `copyr` `argr` `holdr` `clor` `parr`
          (the precision guard).
  obs     `shb` a shared reborrow `let s = &*E` before the do, `*s` read after; `after` `*E` read
          after; `caller` main holds `&*E` through its own value across the call and reads it
          after (not for `opt` chains); `none` nothing (read-only twins only).
"""
import itertools, os, random, sys

HEAD = """struct S2: forget { r: &mut Int }
struct Hd: forget { m: &mut Int }
fn mzs1(h: &mut Int, x: Int) -> Unit { *h = x }
fn rd(h: &mut Int) -> Int { *h }
fn wh(h: Hd) -> Unit { *h.m = 5 }
fn rh(h: Hd) -> Int { *h.m }
fn ws(s: &mut S2) -> Unit { *(*s).r = 5 }
fn rs(s: &mut S2) -> Int { *(*s).r }
fn run0(g: fn() -> Unit) -> Unit { g() }
"""

FIRST = ("S", "M")
INNER = ("S", "M", "rc", "gen", "ref", "box", "fld", "opt")
UNITS = ("fn", "self", "glue", "handed", "dyn")
DOS = ("placew", "copyw", "argw", "holdw", "clow", "parw", "placer", "copyr", "argr", "holdr",
       "clor", "parr")
OBSS = ("shb", "after", "caller", "none")


def chains():
    out = [c for n in (1, 2, 3) for c in itertools.product(FIRST, *([INNER] * (n - 1)))]
    four = [c for c in itertools.product(FIRST, INNER, INNER, INNER) if valid(c)]
    out = [c for c in out if valid(c)]
    return out + random.Random(7100).sample(four, 48)


def valid(chain):
    """No `fld` holding a `Ref`/`Gen` below it (a region-generic struct)."""
    for i, s in enumerate(chain):
        if s == "fld" and any(t in ("ref", "gen") for t in chain[i + 1:]):
            return False
    return True


def owns(chain):
    """Whether a value of the type `chain` builds needs `destroy`."""
    for s in chain:
        if s in ("rc", "box"):
            return True
        if s in ("S", "M", "ref", "gen"):
            return False
    return False


def types(chain, regions):
    """The type of each suffix of `chain` (`tys[i]` is `chain[i:]`'s), and the struct
    declarations its `fld` steps need. `regions` names the `Ref` and `Gen` regions."""
    tys = ["S2"]
    decls = []
    for k, s in enumerate(reversed(chain)):
        t = tys[-1]
        i = len(chain) - 1 - k
        if s in ("S", "M"):
            amp = "&" if s == "S" else "&mut "
            t = amp + (" " if s == "S" and t.startswith("&") else "") + t
        elif s == "rc":
            t = f"Rc[heap] {t}"
        elif s == "box":
            t = f"Box[heap] {t}"
        elif s == "ref":
            t = f"Ref[{regions[0]}] {t}"
        elif s == "gen":
            t = f"Gen[{regions[1]}] {t}"
        elif s == "fld":
            kind = "destruct" if owns(chain[i + 1:]) else "forget"
            decls.append(f"struct F{i}: {kind} {{ f: {t} }}")
            t = f"F{i}"
        elif s == "opt":
            t = f"Option<{t}>"
        tys.append(t)
    return list(reversed(tys)), decls


def access(chain, root):
    """`(opens, closes, e)`: the `match` arms entered on the way down from place `root` along
    `chain`, and the place `e` of the `S2` at its end."""
    e, opens, closes = root, [], []
    for i, s in enumerate(chain):
        if s in ("S", "M", "rc", "box", "ref"):
            e = f"(*{e})"
        elif s == "gen":
            e = f"(*[pn] {e})"
        elif s == "fld":
            e = f"{e}.f"
        elif s == "opt":
            opens.append(f"match &{e} {{ Some(y{i}) => {{")
            closes.append("}, None => 0 }")
            e = f"(*y{i})"
    return opens, closes, e


def do_stmt(do, e):
    return {
        "placew": f"*{e} = 5;", "placer": f"let t1 = *{e};",
        "copyw": f"let q = {e}; *q = 5;", "copyr": f"let q = {e}; let t1 = *q;",
        "argw": f"mzs1({e}, 5);", "argr": f"let t0 = rd({e});",
        "holdw": f"wh(Hd {{ m: {e} }});", "holdr": f"let t0 = rh(Hd {{ m: {e} }});",
        "clow": f"run0(|| -> Unit {{ *{e} = 5; }});", "clor": f"run0(|| -> Unit {{ let t1 = *{e}; }});",
        "parw": f"ws(&mut {e[:-2]});", "parr": f"let t0 = rs(&mut {e[:-2]});",
    }[do]


def caps(cs):
    return f"[{', '.join(cs)}]" if cs else ""


def args(cs):
    return "[" + ", ".join(c.split(":")[0] for c in cs) + "]" if cs else ""


def program(chain, unit, do, obs):
    if obs == "none" and do.endswith("w"):
        return None
    if obs == "caller" and "opt" in chain:
        return None
    has_ref, has_gen = "ref" in chain, "gen" in chain
    if unit in ("self", "glue") and (has_ref or has_gen):
        return None
    # The unit's types name its region parameters; main's name the arena and the pool.
    gtys, gdecls = types(chain, ("r", "g"))
    mtys, mdecls = types(chain, ("ar", "pl"))
    if has_ref or has_gen:
        decls = mdecls if gdecls == mdecls else None
        if decls is None:
            return None
    else:
        decls = mdecls
    gen = "<" + ", ".join(r for r, h in (("r: region", has_ref), ("g: region", has_gen)) if h) + ">"
    gen = gen if gen != "<>" else ""
    ucaps = ["pn: Panic"] if has_gen else []

    def body(root, wrap):
        opens, closes, e0 = access(chain, root)
        e = f"{e0}.r"
        st = do_stmt(do, e)
        if wrap == "handed":
            st = f"run0(|| -> Unit {{ {st} }});"
        shb = f"let s = &*{e};" if obs == "shb" else ""
        res = {"after": f"*{e}", "shb": "*s", "caller": "0", "none": "0"}[obs]
        return " ".join(opens) + f" {shb} {st} {res} " + " ".join(closes)

    # main builds the value inside out: `v0` is the `S2`, `vk` the value of the chain's last k
    # steps but its first; the argument borrows the outermost, `top`.
    setup = ["let n = 0;"]
    if has_ref:
        setup.append("let ar = arena[al]();")
    if has_gen:
        setup.append("let pl = pool[al]();")
    setup.append("let v0 = S2 { r: &mut n };")
    inner = chain[1:]
    kept = []
    for k, s in enumerate(reversed(inner)):
        i = len(inner) - 1 - k
        v = f"v{k}"
        if s in ("S", "M"):
            kept.append(k)
        built = {
            "S": f"&{v}", "M": f"&mut {v}", "rc": f"rc[al]({v})", "box": f"new[al] ({v})",
            "ref": f"alloc_ref(ar, {v})", "gen": f"gen_new(pl, {v})",
            "fld": f"F{i + 1} {{ f: {v} }}", "opt": f"Some<{mtys[i + 2]}>({v})",
        }[s]
        setup.append(f"let v{k + 1} = {built};")
    m = len(inner)
    top = f"v{m}"
    kept.append(m)
    teardown = []
    for k in reversed(kept):
        suffix = inner[m - k:]
        if owns(suffix):
            boxed = "box" in suffix[:next((j for j, t in enumerate(suffix) if t in ("S", "M")), len(suffix))]
            teardown.append(f"destroy[fr] v{k};" if boxed else f"destroy v{k};")
    if has_gen:
        teardown.append("destroy pl;")
    arg = ("&" if chain[0] == "S" else "&mut ") + top
    alloc = unit == "dyn" or any(s in chain for s in ("rc", "box", "ref", "gen"))
    mc = (["al: Alloc"] if alloc else []) + (["fr: Free"] if "box" in chain else []) + (["pn: Panic"] if has_gen else [])
    hold, cread = "", ""
    if obs == "caller":
        _, _, ce = access(inner, top)
        hold, cread = f"let cs = &*{ce}.r; ", " let u = *cs;"
    res = "v +% u" if obs == "caller" else "v"
    um = ucaps

    def main(call, before="", after=""):
        return (f"fn main{caps(mc)}() -> Int {{ {' '.join(setup)} {before}{hold}let v = {call};"
                f"{cread} {after}{' '.join(teardown)} {res} }}\n")

    pre = HEAD + "".join(d + "\n" for d in decls)
    if unit in ("fn", "handed"):
        b = body("x", unit if unit != "fn" else None)
        return pre + f"fn f{gen}{caps(um)}(x: {gtys[0]}) -> Int {{ {b} }}\n" + main(f"f{args(um)}({arg})")
    if unit == "dyn":
        b = body("x", None)
        return pre + main(f"d({arg})", f"let d = dyn[al] |x: {mtys[0]}| -> Int {{ {b} }}; ",
                          "destroy[al] d; ")
    if unit == "self":
        b = body("self.h", None)
        return (pre + "effect Poke { tail op poke() -> Int; }\n"
                f"handler HP(mut h: {mtys[0]}) for Poke {{ tail poke() {{ {b} }} }}\n"
                + main(f"with c = HP({arg}) {{ c.poke() }}"))
    if unit == "glue":
        b = body("self.h", None)
        return (pre + f"struct SG: destruct {{ h: {mtys[0]} }} drop {{ let z = {{ {b} }}; }}\n"
                + main("{ let sg = SG { h: " + arg + " }; destroy sg; 0 }"))
    raise ValueError(unit)


def programs():
    progs = {}
    for c in chains():
        for u, d, o in itertools.product(UNITS, DOS, OBSS):
            s = program(c, u, d, o)
            if s is not None:
                progs[f"{'.'.join(c)}-{u}-{d}-{o}.w"] = s
    return progs


def main():
    if len(sys.argv) != 3 or sys.argv[1] != "--emit":
        sys.exit("usage: routes.py --emit DIR")
    os.makedirs(sys.argv[2], exist_ok=True)
    for n, s in programs().items():
        with open(os.path.join(sys.argv[2], f"depth-{n}"), "w") as fh:
            fh.write(s)


if __name__ == "__main__":
    main()
