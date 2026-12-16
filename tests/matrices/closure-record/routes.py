#!/usr/bin/env python3
"""Route matrix of hole 7379 (decision 7630): a closure is given a copy of a borrow of a handle
whose payload holds an `&mut` made outside, something it runs writes through that `&mut`, the
closure runs some way, and something observes the target. The class: what the closure records of
a write its body makes must be what that write ends, wherever the closure runs (handed on, by
name, boxed, spawned), whoever holds the borrow it copies and whoever writes.

Subject rules: R-Dyn R-Escape R-Loan R-SharedState R-Spawn R-Store W-ClosureBorrow W-Type

usage: routes.py --emit DIR (writes DIR/closure-record-<row>.w); `just matrices closure-record`
checks every program, the interpreter's monitors the oracle, and `just matrices-diff` compares two
builds (scripts/matrices.py).

Program `closure-record-<holder>-<handle>-<leave>-<writer>-<unit>-<obs>`:
  holder  what holds the borrow of the handle, `H`: `param` a function's parameter `x`;
          `local` a borrow `let x = &b` of a handle made in the unit (`main`; no `caller`);
          `sfield` a by-value struct's field `s.h`; `state` a handler state field `self.h` in a
          tail clause (`sfield` and `state` take the heap handles only: a region-generic struct
          or handler is out of the matrix).
  handle  `rc` `&Rc[heap] S2`; `rr` `& &Rc[heap] S2`, a second shared borrow; `ref`
          `&Ref[r] S2`; `gen` `&Gen[r] S2`. `S2 { r: &mut … }` holds the `&mut`, `E` the place
          `<payload of K>.r` over the closure's copy `K`.
  leave   how the copy reaches the closure: `copy` `let hh = H`; `reb` a reborrow
          `let hh = &*H`; `str` the closure names `H` itself.
  writer  what the closure runs: `self` `*E = 5`; a callee handed `K` writing through the place
          (`c1`, `c2`, `c3`: one, two, three calls down), a copy (`c1q`) or handing the `&mut`
          value to `mzs1` (`c1v`, `c2v`, `c3v`); a callee handed the copy at its `&mut` level:
          the payload's `&mut` copied, `let q = E`, and `&mut q` handed to a callee writing
          `**m` (`mq`) or handing `*m` to `mzs1` (`mqv`) (an `&mut` of `K` itself is no
          writer: under `&mut &Rc[_] S2` every write through the payload is R-Loan in the
          callee, decision 7263's exit); `f-<form>` the closure itself writes through
          `let q = E` as write form `<form>` spells it (`FORMS`, copied from
          tests/matrices/handle-copy/routes.py, decision 7330, read with
          spikes/r7100-loan/handle-copy/write-forms.md; `buf` left out: its allocator capability
          would change every unit);
          `cf-<form>` a callee handed `K` does it. The readers, the precision guard: `r1`, `r1v`,
          `r2` (callees that only read), `rself` (the closure reads `*E`), `rmq` (`&mut q`
          handed to a reader), and the read-only forms (`rdb`, `rdq`, `repv`, `aget`, `rbr`).
  unit    how the closure runs: `run0` a literal handed to `run0`; `byname` bound by `let` and
          called; `stored` bound by `let` and then handed to `run0`; `dyn` a `dyn mut` box
          given `K` as its parameter (a box captures no borrow, R-Dyn; no `gen`: the box holds
          no capability to read its payload). A `Nursery` child (`child`) is retired with
          same-thread children (decision 13272).
  obs     `after` a read through `H` after; `caller` the caller holds its own borrow of the
          handle across the call and reads through it after; `none` (the precision guard).
The write forms are generated over leave `copy` and observers `after`, `none` only.
"""
import itertools, os, re, sys


HEAD = """struct S2: forget { r: &mut Int }
fn mzs1(h: &mut Int, x: Int) -> Unit { *h = x }
fn rd(h: &mut Int) -> Int { *h }
fn run0(g: fn() -> Unit) -> Unit { g() }
"""

# handle: (type with `[R]` for the region, payload place over `X`, setup after `let n = …;`,
#          the borrow handed, teardown, the region's local or None, the capabilities reading
#          the payload needs, main's capabilities)
H = {
    "rc": ("&Rc[heap] S2", "(*X)", "let b = rc[al](S2 { r: &mut n });", "&b", "destroy b;",
           None, [], ["al: Alloc"]),
    "rr": ("& &Rc[heap] S2", "(**X)", "let b = rc[al](S2 { r: &mut n }); let rb = &b;", "&rb",
           "destroy b;", None, [], ["al: Alloc"]),
    "ref": ("&Ref[R] S2", "(*X)", "let ar = arena[al](); let b = alloc_ref(ar, S2 { r: &mut n });",
            "&b", "", "ar", [], ["al: Alloc"]),
    "gen": ("&Gen[R] S2", "(*[pn] *X)",
            "let pl = pool[al](); let b = gen_new(pl, S2 { r: &mut n });", "&b", "destroy pl;",
            "pl", ["pn: Panic"], ["al: Alloc", "pn: Panic"]),
}
HOLDERS = ("param", "local", "sfield", "state")
LEAVES = ("copy", "reb", "str")
UNITS = ("run0", "byname", "stored", "dyn")
OBSS = ("after", "caller", "none")

# The write forms of tests/matrices/handle-copy/routes.py (decision 7330): name -> (payload,
# the statements over copy `{q}`). Read-only forms are the precision guard.
FORMS = {
    "rep": ("int", "let o = replace(&mut *{q}, 5);"),
    "repq": ("int", "let o = replace({q}, 5);"),
    "cq": ("int", "mzs1({q}, 5);"),
    "cb": ("int", "mzs1(&mut *{q}, 5);"),
    "blk": ("int", "{{ *{q} = 5; }};"),
    "arm": ("int", "match Some<&mut Int>(&mut *{q}) {{ Some(p) => {{ *p = 5 }}, None => () }};"),
    "rbw": ("int", "let m = &mut *{q}; *m = 5;"),
    "kn": ("int", "let k = || -> Unit {{ *{q} = 5 }}; k();"),
    "kh": ("int", "run0(|| -> Unit {{ *{q} = 5 }});"),
    "fld": ("fld", "(*{q}).f = 5;"),
    "fcb": ("fld", "mzs1(&mut (*{q}).f, 5);"),
    "arep": ("arr", "let o = array_replace(&mut *{q}, 0usize, 5);"),
    "amut": ("arr", "let a = array_mut(&mut *{q}, 0usize); *a = 5;"),
    "stle": ("byt", "store_le(array_view_mut(&mut *{q}), 0, 5u32);"),
    "stlq": ("byt", "store_le(array_view_mut({q}), 0, 5u32);"),
    "rdb": ("int", "let t = rd(&mut *{q});"),
    "rdq": ("int", "let t = rd({q});"),
    "repv": ("int", "let c = *{q}; let o = replace(&mut c, 5);"),
    "aget": ("arr", "let t = array_get(&*{q}, 0usize);"),
    "rbr": ("int", "let m = &mut *{q}; let t = *m;"),
}
# payload: (`S2.r`'s pointee, its initial value, a read of it through `&mut` place `{e}`, the
#          declarations it needs)
PAY = {
    "int": ("Int", "0", "*{e}", ""),
    "fld": ("PF", "PF { f: 0 }", "(*{e}).f", "struct PF: forget { f: Int }\n"),
    "arr": ("Array[1] Int", "[0]", "array_get(&*{e}, 0usize)", ""),
    "byt": ("Array[8] u8", "array_repeat(0u8, 8)", "{{ let w = load_le<u32>(array_view(&*{e}), 0); 0 }}", ""),
}
WRITERS = ("self", "c1", "c1q", "c1v", "c2", "c2v", "c3", "c3v", "mq", "mqv",
           "r1", "r1v", "r2", "rself", "rmq")


def caps(cs):
    return f"[{', '.join(cs)}]" if cs else ""


def args(cs):
    return "[" + ", ".join(c.split(":")[0] for c in cs) + "]" if cs else ""


def helpers(gty, pt, gen, cs, a, used, form):
    """The helpers statement `used` calls (and those they call), over handle type `gty` whose
    payload place over `X` is `pt`."""
    P = lambda y: pt.replace("X", y)  # noqa: E731
    sig = lambda n, t=gty: f"fn {n}{gen}{cs}(y: {t}) -> Unit"  # noqa: E731
    defs = {
        "w1": (sig("w1"), f"*{P('y')}.r = 5"),
        "w1q": (sig("w1q"), f"let q = {P('y')}.r; *q = 5"),
        "w1v": (sig("w1v"), f"mzs1({P('y')}.r, 5)"),
        "w2": (sig("w2"), f"w1{a}(y)"),
        "w2v": (sig("w2v"), f"w1v{a}(y)"),
        "w3": (sig("w3"), f"w2{a}(y)"),
        "w3v": (sig("w3v"), f"w2v{a}(y)"),
        "wmm": ("fn wmm(m: &mut &mut Int) -> Unit", "**m = 5"),
        "wmv": ("fn wmv(m: &mut &mut Int) -> Unit", "mzs1(*m, 5)"),
        "rmm": ("fn rmm(m: &mut &mut Int) -> Unit", "let t = **m;"),
        "r1": (sig("r1"), f"let t = *{P('y')}.r;"),
        "r1v": (sig("r1v"), f"let t = rd({P('y')}.r);"),
        "r2": (sig("r2"), f"r1{a}(y)"),
        "wf": (sig("wf"), f"let q = {P('y')}.r; " + (FORMS[form][1].format(q="q") if form else "")),
    }
    calls = lambda s: set(re.findall(r"\b([a-z0-9]+)(?:\[[^]]*\])?\(", s)) & set(defs)  # noqa: E731
    need, todo = set(), list(calls(used))
    while todo:
        n = todo.pop()
        if n not in need:
            need.add(n)
            todo.extend(calls(defs[n][1]))
    return "".join(f"{s} {{ {b} }}\n" for n, (s, b) in defs.items() if n in need)


def writer_stmt(w, k, e, a):
    """What the closure runs over its copy `k` (payload place `e`), as writer `w` says."""
    if w.startswith("f-"):
        return f"let q = {e}; " + FORMS[w[2:]][1].format(q="q")
    if w.startswith("cf-"):
        return f"wf{a}({k});"
    return {
        "self": f"*{e} = 5;", "c1": f"w1{a}({k});", "c1q": f"w1q{a}({k});",
        "c1v": f"w1v{a}({k});", "c2": f"w2{a}({k});", "c2v": f"w2v{a}({k});",
        "c3": f"w3{a}({k});", "c3v": f"w3v{a}({k});",
        "mq": f"let q = {e}; wmm(&mut q);", "mqv": f"let q = {e}; wmv(&mut q);",
        "r1": f"r1{a}({k});", "r1v": f"r1v{a}({k});", "r2": f"r2{a}({k});",
        "rself": f"let t = *{e};", "rmq": f"let q = {e}; rmm(&mut q);",
    }[w]


def program(holder, hn, lv, w, unit, obs):
    heap = hn in ("rc", "rr")
    if holder in ("sfield", "state") and not heap or unit == "dyn" and hn == "gen":
        return None
    if holder == "local" and obs == "caller":
        return None
    ty, pt, setup, arg, td, region, rcaps, mcaps = H[hn]
    form = w.split("-", 1)[1] if "-" in w else None
    pay = PAY[FORMS[form][0]] if form else PAY["int"]
    pty, init, read, decls = pay
    head = decls + HEAD.replace("struct S2: forget { r: &mut Int }",
                                f"struct S2: forget {{ r: &mut {pty} }}", 1)
    gen = "<r: region>" if region else ""
    gty = ty.replace("[R]", "[r]")
    lty = ty.replace("[R]", f"[{region}]") if region else ty
    a = args(rcaps)
    # The unit's capabilities: reading the payload's, and `al` to box the closure.
    ucaps = list(rcaps) + (["al: Alloc"] if unit == "dyn" else [])
    hp = {"param": "x", "local": "x", "sfield": "s.h", "state": "self.h"}[holder]
    k = {"copy": "hh", "reb": "hh", "str": hp}[lv]
    leave = {"copy": f"let hh = {hp};", "reb": f"let hh = &*{hp};", "str": ""}[lv]
    e = pt.replace("X", k) + ".r"
    st = writer_stmt(w, k, e, a)
    # A box captures no borrow (R-Dyn): it is given the copy as its parameter `kk`.
    kty = lty if holder == "local" else gty
    std = writer_stmt(w, "kk", pt.replace("X", "kk") + ".r", a)
    if unit == "run0":
        run = f"run0(|| -> Unit {{ {st} }});"
    elif unit == "byname":
        run = f"let g = || -> Unit {{ {st} }}; g();"
    elif unit == "stored":
        run = f"let g = || -> Unit {{ {st} }}; run0(g);"
    else:
        run = (f"let d = dyn[al] mut |kk: {kty}| -> Unit {{ {std} }}; d({k}); "
               "destroy[al] d;")
    res = read.format(e=pt.replace("X", hp) + ".r") if obs == "after" else "0"
    body = f"{leave} {run} {res}"
    pre = head + helpers(gty, pt, gen, caps(rcaps), a, std if unit == "dyn" else st, form)
    mc = list(dict.fromkeys(mcaps))
    hold = (f"let cb = {arg}; ", f" let u = {read.format(e=pt.replace('X', 'cb') + '.r')};") \
        if obs == "caller" else ("", "")

    def main(call):
        return (f"fn main{caps(mc)}() -> Int {{ let n = {init}; {setup} {hold[0]}let v = {call};"
                f"{hold[1]} {td} v }}\n")

    if holder == "param":
        return pre + f"fn f{gen}{caps(ucaps)}(x: {gty}) -> Int {{ {body} }}\n" \
            + main(f"f{args(ucaps)}({arg})")
    if holder == "sfield":
        return (pre + f"struct HS: forget {{ h: {ty} }}\n"
                f"fn f{caps(ucaps)}(s: HS) -> Int {{ {body} }}\n"
                + main(f"f{args(ucaps)}(HS {{ h: {arg} }})"))
    if holder == "state":
        return (pre + "effect Poke { tail op poke() -> Int; }\n"
                f"handler HP{caps(ucaps)}(h: {ty}) for Poke {{ tail poke() {{ {body} }} }}\n"
                + main(f"with c0 = HP{args(ucaps)}({arg}) {{ c0.poke() }}"))
    return pre + (f"fn main{caps(mc)}() -> Int {{ let n = {init}; {setup} let x = {arg}; "
                  f"let v = {{ {body} }}; {td} v }}\n")


def programs():
    progs = {}
    for holder, hn, lv, w, u, o in itertools.product(HOLDERS, H, LEAVES, WRITERS, UNITS, OBSS):
        s = program(holder, hn, lv, w, u, o)
        if s is not None:
            progs[f"closure-record-{holder}-{hn}-{lv}-{w}-{u}-{o}"] = s
    forms = [f"{p}-{f}" for f in FORMS for p in ("f", "cf")]
    for holder, hn, w, u, o in itertools.product(HOLDERS, H, forms, UNITS, ("after", "none")):
        s = program(holder, hn, "copy", w, u, o)
        if s is not None:
            progs[f"closure-record-{holder}-{hn}-copy-{w}-{u}-{o}"] = s
    return progs


def main():
    if sys.argv[1:2] != ["--emit"] or len(sys.argv) != 3:
        sys.exit(__doc__)
    os.makedirs(sys.argv[2], exist_ok=True)
    for n, s in programs().items():
        with open(f"{sys.argv[2]}/{n}.w", "w") as fh:
            fh.write(s)


if __name__ == "__main__":
    main()
