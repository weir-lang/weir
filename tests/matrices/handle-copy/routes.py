#!/usr/bin/env python3
"""Route matrix of decision 7299 (finding 7293; `just mutate-set` mutant 10956 of
R-loan-received-handle-handed-gen): a unit receives, under a shared position, a handle whose
payload holds an `&mut` made outside; the `&mut` *value* leaves the payload (a copy, an argument,
a struct, a block, a binder, a helper's result, a capture), something is done through the copy,
and something observes the target.

Subject rules: R-Dyn R-Escape R-Loan R-SharedState W-ClosureBorrow W-Type

usage: routes.py --emit DIR (writes DIR/handle-copy-<row>.w); `just matrices handle-copy` checks every program and
runs the monitors over the accepted ones (scripts/matrices.py, tests/matrices/list.txt). Results history:
spikes/r7100-loan/handle-copy/.

Program `<handle>-<unit>-<leave>-<thru>-<obs>`:
  handle  what holds the `&mut`: `rc` `&Rc[heap] S2`; `ref` `&Ref[r] S2`; `gen` `&Gen[r] S2`;
          `deep` `&Rc[heap] S3`, the `S2` in an `Rc` in the payload (two handles deep); `box`
          `&Box[heap] S2` (no handle: frozen storage, the control of W-Type clause 15); `rr`
          `& &Rc[heap] S2`, the handle behind a second shared borrow (`f(&rb)`, `rb = &b`;
          decision 7312); `lock`
          the `&Rc[heap] S2` a `Mutex` payload holds, received as `with_lock`'s callback
          parameter `&mut &Rc[heap] S2` (its own unit); `state` handler state `mut s: S2`,
          the `&mut` in `self.s.r` (units `self`, `glue` only).
  unit    what receives it: `fn` a function's parameter; `byval` a by-value holder
          `SH { h: … }` (heap handles); `handed` a closure capturing the parameter handed to
          `run0`; `byname` called by name; `dyn` a `dyn` literal's parameter; `clause` an op
          clause's parameter (heap handles); `self` a
          handler field `self.h` in a clause; `glue` a `destruct` struct's field in its drop
          glue; `local` (control) a handle made in `main`, borrowed `let x = &b`.
  leave   how the `&mut` value leaves the payload `E` (= `P.r`): `copy` `let q = E`; `argw` an
          argument to a callee that writes (`mzs1(E, 5)`); `argr` to one that only reads
          (`rd(E)`); `hdw`/`hdr` in a struct `Hd { m: E }` handed by value to a callee that writes
          (`wh`) or reads (`rh`) through it; `struct` `Hd { m: E }`; `block` `let q = { E }`; `match` a binder of
          `match Some(E)`; `ret` a helper's result `get(x)`; `capture` `let q = E` captured by an
          inner closure called by name, which does `thru`.
  thru    through the copy: `w` a write `*q = 5`; `r` a read only; `reb` a reborrow `&*q`, a
          write through the handle `*E = 6`, the reborrow read; `none` nothing (`argw`/`argr`,
          `hdw`/`hdr`: the callee's `w`/`r` only); or one of the write forms `FORMS` (decision
          7330), each over leave `copy` only, one handle of each family (`rc`, `gen`, `ref`,
          `rr`, `state`) and every unit, observed `after`, `caller` or `none`: the same write
          (or a read, the precision guard) spelled another way, `S2`'s payload the form's.
  obs     `after` a read `*E` through the handle after; `shb` a shared borrow `&*E` taken before
          the leave, read after; `caller` the caller holding `&b` across the call, reading
          through it after; `none`.

Program `fld-<holder>-<mut><recv>-<unit>-<leave>-<form>-<obs>` (decision 7369, `field_programs`):
what a handler state field `h` is (`FH`: a shared borrow of a handle, the handle itself, the
borrow in a struct), declared `mut` (`m`) or not (`c`), under an exclusive (`x`) or `shared`
(`s`) receiver, reached from a clause, `finally`, drop glue, a callee handed the field's copy or a
closure capturing it (`FUNITS`), the form over a local copy or over `E` itself (`FLEAVES`),
observed as `FORMS` rows are or through `&*E` (`shb`) or `&*self.h` (`shh`) taken before.

Program `fld-hand-<holder>-<what>-<to>-<live>-<unit>` (decision 7374, `hand_programs`): a unit
hands on what a handler state field holds, a handle whose payload holds an `&mut`, while a shared
borrow of that `&mut`'s target is live. holder: `rc` the field `&Rc[heap] S2`; `st` the
`&Rc[heap] S2` in a struct `HS` held in state; `deep` `&Rc[heap] S3`, two handles down. what is
handed: `fld` the field's handle itself; `copy` a local copy `let k = …`; `reb` a reborrow
`&*…`; `ref` a borrow of it `&…` (`& &Rc`, no `op`). To what: `w` a writer callee; `r` a
reader callee; `kn` a closure calling the writer, called by name; `kh` that closure handed to
`run0`; `op` an op of another capability whose clause
writes; `bi` the payload's `&mut` handed to the
built-in `replace`. The live borrow: `shb` `&*E` taken before; `cpy` taken through a copy of the
handle; `str` held by a struct `W`; `none` none. unit: `clause`, `finally`, drop `glue` (no
capabilities: no `op`), and `fn`, the function-parameter analogue (the control). A `Nursery`
child's capture (`child`), unit and writer, is retired with same-thread children (decision 13272).

Program `wr-<handle>-<unit>-<writer>-<obs>` (hole 7377, `writer_programs`): who writes the
payload's `&mut` (`WRITERS`): the unit's body (`dir`, `dcp`), a callee handed the received
borrow writing through the place, a copy, or handing the `&mut` value to `mzs1` (`c1`, `c1q`,
`c1v`), the same one and two calls deeper (`c2*`, `c3*`), a callee handed a reborrow of the
handle (`hnd`), a callee handed `&mut` of the unit's copy of the `&mut` (`mcap`, `mcapq`), a
closure called by name inside the unit's (`knd`, `knv`), a capability's op whose clause writes
(`op`, `opq`; heap handles), and the readers at every depth (`r1`, `r1v`, `r2`, `r2v`, `r3`,
`rkn`, `rm`); × the handles `rc`, `gen`, `ref`, `rr` and `fld` (a handler state field
`h: &Rc[heap] S2`, the unit a tail clause) × the units `fn`, `handed`, `byname`, `dyn` (a
literal given `&mut rb`) × observed `after` or by the `caller`.
"""
import itertools, os, re, sys

HEAD = """struct S2: forget { r: &mut Int }
struct S3: destruct { c: Rc[heap] S2 }
struct Hd: forget { m: &mut Int }
fn mzs1(h: &mut Int, x: Int) -> Unit { *h = x }
fn rd(h: &mut Int) -> Int { *h }
fn wh(h: Hd) -> Unit { *h.m = 5 }
fn rh(h: Hd) -> Int { *h.m }
fn run0(g: fn() -> Unit) -> Unit { g() }
"""

# handle: (type with `[R]` for the region, payload place over `X`, setup, argument, teardown,
#          the region's local or None, the unit's capabilities, main's capabilities)
H = {
    "rc": ("&Rc[heap] S2", "(*X)", "let n = 0; let b = rc[al](S2 { r: &mut n });", "&b",
           "destroy b;", None, [], ["al: Alloc"]),
    "rr": ("& &Rc[heap] S2", "(**X)", "let n = 0; let b = rc[al](S2 { r: &mut n }); let rb = &b;",
           "&rb", "destroy b;", None, [], ["al: Alloc"]),
    "ref": ("&Ref[R] S2", "(*X)",
            "let n = 0; let ar = arena[al](); let b = alloc_ref(ar, S2 { r: &mut n });", "&b",
            "", "ar", [], ["al: Alloc"]),
    "gen": ("&Gen[R] S2", "(*[pn] *X)",
            "let n = 0; let pl = pool[al](); let b = gen_new(pl, S2 { r: &mut n });", "&b",
            "destroy pl;", "pl", ["pn: Panic"], ["al: Alloc", "pn: Panic"]),
    "deep": ("&Rc[heap] S3", "(*(*X).c)",
             "let n = 0; let b = rc[al](S3 { c: rc[al](S2 { r: &mut n }) });", "&b",
             "destroy b;", None, [], ["al: Alloc"]),
    "box": ("&Box[heap] S2", "(*X)", "let n = 0; let b = new[al] S2 { r: &mut n };", "&b",
            "destroy[fr] b;", None, [], ["al: Alloc", "fr: Free"]),
}
UNITS = ("fn", "byval", "handed", "byname", "dyn", "clause", "self", "glue", "local")
LEAVES = ("copy", "argw", "argr", "hdw", "hdr", "struct", "block", "match", "ret", "capture")
THRUS = ("w", "r", "reb", "none")
OBSS = ("after", "shb", "caller", "none")

# The write forms (decision 7330; spikes/r7100-loan/handle-copy/write-forms.md): name ->
# (payload, the statements over copy `{q}`). Read-only forms are the precision guard.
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
    # The copy itself the store's operand, no `&mut` taken: only the store's own write ends the
    # entry loan (`write_through_operand`; decision 7333, whose `→ ()` mutant no row above saw).
    "stlq": ("byt", "store_le(array_view_mut({q}), 0, 5u32);"),
    "buf": ("buf", "buf_push<Int>[al](&mut *{q}, 5);"),
    # read-only: a reborrow handed to a reader, the copy handed to one, `replace` on a copy of
    # the value, an element read; `rbr` makes an `&mut` and only reads (clause 15: a write).
    "rdb": ("int", "let t = rd(&mut *{q});"),
    "rdq": ("int", "let t = rd({q});"),
    "repv": ("int", "let c = *{q}; let o = replace(&mut c, 5);"),
    "aget": ("arr", "let t = array_get(&*{q}, 0usize);"),
    "rbr": ("int", "let m = &mut *{q}; let t = *m;"),
}
FORM_HANDLES = ("rc", "gen", "ref", "rr", "state")
FORM_OBSS = ("after", "caller", "none")
# payload: (`S2.r`'s pointee, its initial value, a read of it through `&mut` place `{e}`, the
#          declarations it needs)
PAY = {
    "int": ("Int", "0", "*{e}", ""),
    "fld": ("PF", "PF { f: 0 }", "(*{e}).f", "struct PF: forget { f: Int }\n"),
    "arr": ("Array[1] Int", "[0]", "array_get(&*{e}, 0usize)", ""),
    "byt": ("Array[8] u8", "array_repeat(0u8, 8)", "{{ let w = load_le<u32>(array_view(&*{e}), 0); 0 }}", ""),
    "buf": ("Buf<Int>[heap]", "buf_with_capacity<Int>[al](1usize)", "{{ let w = (*{e}).len; 0 }}",
            "use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push};\n"),
}


def payload(thru):
    """`thru`'s payload: the `HEAD` it is checked under, `let n = …;`, and a read of `{e}`."""
    ty, init, read, decls = PAY[FORMS[thru][0] if thru in FORMS else "int"]
    head = decls + HEAD.replace("struct S2: forget { r: &mut Int }",
                                f"struct S2: forget {{ r: &mut {ty} }}", 1)
    return head, f"let n = {init};", lambda e: read.format(e=e)


def leave(kind, e, thru, getter):
    """The statements moving `&mut` value `e` out of the payload and doing `thru` through it."""
    def through(q):
        if thru in FORMS:
            return FORMS[thru][1].format(q=q)
        return {"w": f"*{q} = 5;", "r": f"let t1 = *{q};",
                "reb": f"let rr = &*{q}; *{e} = 6; let t2 = *rr;", "none": ""}[thru]
    if kind == "argw":
        return f"mzs1({e}, 5);" if thru == "w" else None
    if kind == "argr":
        return f"let t0 = rd({e});" if thru == "r" else None
    if kind == "hdw":
        return f"wh(Hd {{ m: {e} }});" if thru == "w" else None
    if kind == "hdr":
        return f"let t0 = rh(Hd {{ m: {e} }});" if thru == "r" else None
    if kind == "copy":
        return f"let q = {e}; {through('q')}"
    if kind == "struct":
        return f"let h = Hd {{ m: {e} }}; {through('h.m')}"
    if kind == "block":
        return f"let q = {{ {e} }}; {through('q')}"
    if kind == "match":
        return f"match Some<&mut Int>({e}) {{ Some(q) => {{ {through('q')} }}, None => () }};"
    if kind == "ret":
        return f"let q = {getter}; {through('q')}"
    if kind == "capture":
        return f"let q = {e}; let k = || -> Unit {{ {through('q')} }}; k();"
    raise ValueError(kind)


def caps(cs):
    return f"[{', '.join(cs)}]" if cs else ""


def args(cs):
    return "[" + ", ".join(c.split(":")[0] for c in cs) + "]" if cs else ""


def program(hn, unit, lv, thru, obs):
    if hn == "lock":
        return lock_program(unit, lv, thru, obs)
    if hn == "state":
        return state_program(unit, lv, thru, obs)
    ty, pt, setup, arg, td, region, ucaps, mcaps = H[hn]
    head, init, read = payload(thru)
    setup = setup.replace("let n = 0;", init, 1)
    if thru in FORMS and FORMS[thru][0] == "buf":
        ucaps, mcaps, td = ucaps + ["al: Alloc[heap]"], mcaps + ["fr: Free"], td + " destroy[fr] n;"
    heap = region is None
    if unit in ("byval", "clause", "self", "glue") and not heap:
        return None
    if obs == "caller" and unit == "local":
        return None
    gen = "<r: region>" if region else ""
    gty = ty.replace("[R]", "[r]")
    lty = ty.replace("[R]", f"[{region}]") if region else ty
    # The helper of `ret`, over the type the unit names.
    gsig = f"fn get{gen}{caps(ucaps)}(y: {gty}) -> &mut Int {{ {pt.replace('X', 'y')}.r }}\n"
    pre = head + (gsig if lv == "ret" else "")

    def body(x, closure):
        """The unit's statements over received place `x` and its result; `closure` wraps the
        leave in a closure run as the unit says."""
        e = pt.replace("X", x) + ".r"
        g = f"get{args(ucaps)}({x})"
        st = leave(lv, e, thru, g)
        if st is None:
            return None
        if closure == "handed":
            st = f"run0(|| -> Unit {{ {st} }});"
        elif closure == "byname":
            st = f"let g0 = || -> Unit {{ {st} }}; g0();"
        shb = f"let s = &*{e};" if obs == "shb" else ""
        res = {"after": read(e), "shb": "*s", "caller": "0", "none": "0"}[obs]
        return f"{shb} {st} {res}"

    hold = (f"let cb = {arg}; ", f" let u = {read(pt.replace('X', 'cb') + '.r')};") if obs == "caller" else ("", "")
    um = list(ucaps)

    def main(call, extra=""):
        mc = list(dict.fromkeys(mcaps))
        return (f"fn main{caps(mc)}() -> Int {{ {setup} {hold[0]}{extra}let v = {call};"
                f"{hold[1]} {td} v }}\n")

    if unit in ("fn", "handed", "byname"):
        b = body("x", unit if unit != "fn" else None)
        if b is None:
            return None
        return pre + f"fn f{gen}{caps(um)}(x: {gty}) -> Int {{ {b} }}\n" + main(f"f{args(um)}({arg})")
    if unit == "byval":
        b = body("x.h", None)
        if b is None:
            return None
        return (pre + f"struct SH: forget {{ h: {ty} }}\n"
                + f"fn f{caps(um)}(x: SH) -> Int {{ {b} }}\n" + main(f"f{args(um)}(SH {{ h: {arg} }})"))
    if unit == "dyn":
        b = body("x", None)
        if b is None:
            return None
        mc = mcaps if "al: Alloc" in mcaps else mcaps + ["al: Alloc"]
        return pre + (f"fn main{caps(mc)}() -> Int {{ {setup} {hold[0]}"
                      f"let d = dyn[al] |x: {lty}| -> Int {{ {b} }}; let v = d({arg}); destroy[al] d;"
                      f"{hold[1]} {td} v }}\n")
    if unit == "clause":
        b = body("x", None)
        if b is None:
            return None
        return (pre + f"effect Poke {{ tail op poke(x: {ty}) -> Int; }}\n"
                f"handler HP for Poke {{ tail poke(x: {ty}) {{ {b} }} }}\n"
                + main(f"with c = HP {{ c.poke({arg}) }}"))
    if unit == "self":
        b = body("self.h", None)
        if b is None:
            return None
        return (pre + "effect Poke { tail op poke() -> Int; }\n"
                f"handler HP(mut h: {ty}) for Poke {{ tail poke() {{ {b} }} }}\n"
                + main(f"with c = HP({arg}) {{ c.poke() }}"))
    if unit == "glue":
        b = body("self.h", None)
        if b is None:
            return None
        return (pre + f"struct SG: destruct {{ h: {ty} }} drop {{ let z = {{ {b} }}; }}\n"
                + main("{ let sg = SG { h: " + arg + " }; destroy sg; 0 }"))
    if unit == "local":
        b = body("x", None)
        if b is None:
            return None
        return pre + f"fn main{caps(mcaps)}() -> Int {{ {setup} let x = {arg}; let v = {{ {b} }}; {td} v }}\n"
    raise ValueError(unit)


def lock_program(unit, lv, thru, obs):
    """A `Mutex` payload `rb = &b`, received by `with_lock`'s callback as `x: &mut &Rc S2`."""
    if unit != "fn" or obs == "caller":
        return None
    e = "(**x).r"
    st = leave(lv, e, thru, "get(*x)")
    if st is None:
        return None
    shb = f"let s = &*{e};" if obs == "shb" else ""
    res = {"after": f"*{e}", "shb": "*s", "none": "0"}[obs]
    gsig = "fn get(y: &Rc[heap] S2) -> &mut Int { (*y).r }\n"
    return (HEAD + (gsig if lv == "ret" else "") + "fn main[al: Alloc, l: Lock]() -> Int { let n = 0; "
            "let b = rc[al](S2 { r: &mut n }); let rb = &b; let m = mutex(rb); "
            f"let v = l.with_lock(&m, |x: &mut &Rc[heap] S2| -> Int {{ {shb} {st} {res} }}); "
            "let u = *(*rb).r; destroy b; v +% u }\n")


def state_program(unit, lv, thru, obs):
    """Handler state `mut s: S2` (or a glue field `s: S2`), the `&mut` in `self.s.r`."""
    if unit not in ("self", "glue") or obs == "caller":
        return None
    if thru in FORMS and FORMS[thru][0] == "buf":
        return None
    head, init, read = payload(thru)
    e = "self.s.r"
    st = leave(lv, e, thru, "get(&self.s)")
    if st is None:
        return None
    shb = f"let s = &*{e};" if obs == "shb" else ""
    res = {"after": read(e), "shb": "*s", "none": "0"}[obs]
    gsig = "fn get(y: &S2) -> &mut Int { (*y).r }\n"
    if unit == "self":
        return (head + (gsig if lv == "ret" else "") + "effect Poke { tail op poke() -> Int; }\n"
                f"handler HP(mut s: S2) for Poke {{ tail poke() {{ {shb} {st} {res} }} }}\n"
                f"fn main() -> Int {{ {init} let v = with c = HP(S2 {{ r: &mut n }}) {{ c.poke() }}; v }}\n")
    last = "n" if init == "let n = 0;" else "0"
    return (head + (gsig if lv == "ret" else "") + f"struct SG: destruct {{ s: S2 }} drop {{ let z = {{ {shb} {st} {res} }}; }}\n"
            f"fn main() -> Int {{ {init} let sg = SG {{ s: S2 {{ r: &mut n }} }}; destroy sg; {last} }}\n")


# What a handler state field is (decision 7369; mutant 57439 of
# R-loan-state-frozen-field-handle-write): holder -> (the field's type, its constructor argument,
# the payload place over the field's place `X`, a copy of the field handed on (`callee`, `kcap`),
# that copy's type, the payload place over the copy `Y`, the handler's generics and capabilities,
# main's setup, teardown and capabilities). `own` is the handle itself, which `finally` (or
# glue) destroys; `st` the borrow of the handle in a struct held in state.
FH = {
    "rc": ("&Rc[heap] S2", "&b", "(*X)", "X", "&Rc[heap] S2", "(*Y)", "", [],
           "let n = 0; let b = rc[al](S2 { r: &mut n });", "destroy b;", ["al: Alloc"]),
    "rr": ("& &Rc[heap] S2", "&rb", "(**X)", "X", "& &Rc[heap] S2", "(**Y)", "", [],
           "let n = 0; let b = rc[al](S2 { r: &mut n }); let rb = &b;", "destroy b;", ["al: Alloc"]),
    "ref": ("&Ref[r] S2", "&b", "(*X)", "X", "&Ref[r] S2", "(*Y)", "<r: region>", [],
            "let n = 0; let ar = arena[al](); let b = alloc_ref(ar, S2 { r: &mut n });", "",
            ["al: Alloc"]),
    "gen": ("&Gen[r] S2", "&b", "(*[pn] *X)", "X", "&Gen[r] S2", "(*[pn] *Y)", "<r: region>",
            ["pn: Panic"], "let n = 0; let pl = pool[al](); let b = gen_new(pl, S2 { r: &mut n });",
            "destroy pl;", ["al: Alloc", "pn: Panic"]),
    "own": ("Rc[heap] S2", "rc[al](S2 { r: &mut n })", "(*X)", "&X", "&Rc[heap] S2", "(*Y)", "",
            ["fr: Free[heap]"], "let n = 0;", "", ["al: Alloc", "fr: Free"]),
    "st": ("HS", "HS { c: &b }", "(*X.c)", "X.c", "&Rc[heap] S2", "(*Y)", "", [],
           "let n = 0; let b = rc[al](S2 { r: &mut n });", "destroy b;", ["al: Alloc"]),
}
# units a state is reached from: a clause; `finally`; drop glue of a struct holding the field
# (no `mut`, no receiver); a callee handed the field's copy from a clause, the clause reading
# after; a closure in a clause capturing the field's copy, called by name.
FUNITS = ("clause", "finally", "glue", "callee", "kcap")
# the leave: `copy` a local `let q = E` (the existing rows' form), `inl` the form over `E` itself
FLEAVES = ("copy", "inl")
# observed: the existing `after`, `caller`, `none`; `shb` a shared borrow `&*E` of the payload's
# `&mut`'s target taken before, read after; `shh` a shared borrow of the field's referent (the
# handle, `&*self.h`; `&self.h` for `own`, `st`) taken before, the target read through it after.
FOBSS = FORM_OBSS + ("shb", "shh")


def field_program(hn, mut, recv, unit, lv, thru, obs):
    """Handler state field `h` of holder `hn` (`mut` declared or not, `shared` receiver or not)
    whose payload's `&mut` the write form `thru` goes through, from `unit`."""
    fty, farg, fpt, cexp, cty, cpt, gen, hcaps, setup, td, mcaps = FH[hn]
    if unit == "glue" and (mut or recv or gen):
        return None
    # the callee takes only what its place needs (`gen`'s panic site), never `own`'s `Free`
    ccaps = [c for c in hcaps if c.startswith("pn:")]
    if obs == "caller" and hn == "own":
        return None
    if FORMS[thru][0] == "buf":
        return None
    head, init, read = payload(thru)
    head += "struct HS: forget { c: &Rc[heap] S2 }\n"
    setup = setup.replace("let n = 0;", init, 1)

    def stmts(place, pt):
        e = pt.replace("X", place).replace("Y", place) + ".r"
        q = "q" if lv == "copy" else e
        st = (f"let q = {e}; " if lv == "copy" else "") + FORMS[thru][1].format(q=q)
        return e, st

    if unit in ("clause", "finally", "glue"):
        e, st = stmts("self.h", fpt)
    elif unit == "callee":
        _, cst = stmts("y", cpt)
        e = fpt.replace("X", "self.h") + ".r"
        st = f"let t = fw{args(ccaps)}({cexp.replace('X', 'self.h')});"
    else:
        e = fpt.replace("X", "self.h") + ".r"
        _, kst = stmts("hh", cpt)
        st = f"let hh = {cexp.replace('X', 'self.h')}; let k = || -> Unit {{ {kst} }}; k();"
    borrowed = hn in ("own", "st")
    sh_x = "(*s)" if borrowed else "s"
    pre_ = {"shb": f"let s = &*{e};", "shh": f"let s = {'&self.h' if borrowed else '&*self.h'};"}
    res = {"after": read(e), "none": "0", "caller": "0", "shb": read("s"),
           "shh": read(fpt.replace("X", sh_x) + ".r")}[obs]
    body = f"{pre_.get(obs, '')} {st} {res}"
    callee = ""
    if unit == "callee":
        callee = f"fn fw{gen}{caps(ccaps)}(y: {cty}) -> Int {{ {cst} 0 }}\n"
    hold = (f"let cb = {farg}; ", f" let u = {read(fpt.replace('X', 'cb') + '.r')};") \
        if obs == "caller" else ("", "")
    m = "mut " if mut else ""
    sh_ = " shared" if recv else ""
    rel = "let b = self.h; destroy[fr] b" if hn == "own" else ""
    if unit == "glue":
        gcaps = list(dict.fromkeys(mcaps + (["fr: Free"] if hn == "own" else [])))
        des = "destroy[fr] sg;" if hn == "own" else "destroy sg;"
        return (head + f"struct SG{gen}: destruct {{ h: {fty} }} drop {{ let z = {{ {body} }}; }}\n"
                + f"fn main{caps(gcaps)}() -> Int {{ {setup} {hold[0]}let sg = SG {{ h: {farg} }}; "
                f"{des}{hold[1]} {td} 0 }}\n")
    if unit == "finally":
        clauses = f"tail poke() {{ 0 }} finally {{ let z = {{ {body} }}; {rel} }}"
    else:
        clauses = f"tail poke() {{ {body} }}" + (f" finally {{ {rel} }}" if rel else "")
    hdr = (f"handler HP{gen}{caps(hcaps)}({m}h: {fty}) for Poke{sh_} {{ {clauses} }}\n")
    inst = f"HP{args(hcaps)}({farg})"
    return (head + callee + "effect Poke { tail op poke() -> Int; }\n" + hdr
            + f"fn main{caps(mcaps)}() -> Int {{ {setup} {hold[0]}let v = with c = {inst} {{ c.poke() }};"
            f"{hold[1]} {td} v }}\n")


def field_programs():
    progs = {}
    for hn, mut, recv, u, lv, t, o in itertools.product(FH, (False, True), (False, True), FUNITS,
                                                         FLEAVES, FORMS, FOBSS):
        s = field_program(hn, mut, recv, u, lv, t, o)
        if s is not None:
            mk = ("m" if mut else "c") + ("s" if recv else "x")
            progs[f"fld-{hn}-{mk}-{u}-{lv}-{t}-{o}.w"] = s
    return progs


# What a unit hands on of a state field (decision 7374): holder -> (the field's type, its
# constructor argument, the handle borrow over the field's place `X`, the payload place over a
# handle borrow `Y`, the callees' suffix, main's setup).
HAND = {
    "rc": ("&Rc[heap] S2", "&b", "X", "(*Y)", "",
           "let n = 0; let b = rc[al](S2 { r: &mut n });"),
    "st": ("HS", "HS { c: &b }", "X.c", "(*Y)", "",
           "let n = 0; let b = rc[al](S2 { r: &mut n });"),
    "deep": ("&Rc[heap] S3", "&b", "X", "(*(*Y).c)", "3",
             "let n = 0; let b = rc[al](S3 { c: rc[al](S2 { r: &mut n }) });"),
}
HAND_WHAT = ("fld", "copy", "reb", "ref")
HAND_TO = ("w", "r", "kn", "kh", "op", "bi")
HAND_LIVE = ("shb", "cpy", "str", "none")
HAND_UNITS = ("clause", "finally", "glue", "fn")
HAND_HEAD = """struct S2: forget { r: &mut Int }
struct S3: destruct { c: Rc[heap] S2 }
struct HS: forget { c: &Rc[heap] S2 }
struct W: forget { r: &Int }
fn fw(y: &Rc[heap] S2) -> Unit { *(*y).r = 5 }
fn fr(y: &Rc[heap] S2) -> Int { *(*y).r }
fn fw3(y: &Rc[heap] S3) -> Unit { *(*(*y).c).r = 5 }
fn fr3(y: &Rc[heap] S3) -> Int { *(*(*y).c).r }
fn fwr(y: & &Rc[heap] S2) -> Unit { *(**y).r = 5 }
fn frr(y: & &Rc[heap] S2) -> Int { *(**y).r }
fn fw3r(y: & &Rc[heap] S3) -> Unit { *(*(**y).c).r = 5 }
fn fr3r(y: & &Rc[heap] S3) -> Int { *(*(**y).c).r }
fn run0(g: fn() -> Unit) -> Unit { g() }
effect Poke { tail op poke() -> Int; }
effect Wr { tail op wr(y: &Rc[heap] S2) -> Unit; tail op wr3(y: &Rc[heap] S3) -> Unit; }
handler HW for Wr { tail wr(y: &Rc[heap] S2) { *(*y).r = 5 } tail wr3(y: &Rc[heap] S3) { *(*(*y).c).r = 5 } }
"""


def hand_program(hn, what, to, live, unit):
    fty, farg, hb, pay, sfx, setup = HAND[hn]
    if (unit == "glue" and to == "op") or (what == "ref" and to == "op"):
        return None
    f = "x" if unit == "fn" else "self.h"
    hf = hb.replace("X", f)
    p = lambda y: pay.replace("Y", y)  # noqa: E731
    pre, e = {"fld": ("", hf), "copy": (f"let k = {hf};", "k"), "reb": ("", f"&*{hf}"),
              "ref": ("", f"&{hf}")}[what]
    # `ref` hands a borrow of the field's handle borrow, `& &Rc`: its callees end in `r`.
    cs, pe = (sfx + "r", f"*{e}") if what == "ref" else (sfx, e)
    hand = {"w": f"fw{cs}({e});", "r": f"let t = fr{cs}({e});",
            "kn": f"let kk = || -> Unit {{ fw{cs}({e}) }}; kk();",
            "kh": f"run0(|| -> Unit {{ fw{cs}({e}) }});", "op": f"q.wr{sfx}({e});",
            "bi": f"let o = replace({p(pe)}.r, 5);"}[to]
    lv = {"shb": f"let s = &*{p(hf)}.r;", "cpy": f"let j = {hf}; let s = &*{p('j')}.r;",
          "str": f"let w = W {{ r: &*{p(hf)}.r }};", "none": ""}[live]
    res = {"shb": "*s", "cpy": "*s", "str": "*w.r", "none": "0"}[live]
    body = f"{lv} {pre} {hand} {res}"
    ucaps = {"op": ["q: Wr"]}.get(to, [])
    main = f"fn main[al: Alloc]() -> Int {{ {setup} "
    wrap = (lambda s: f"with q = HW {{ {s} }}") if to == "op" else (lambda s: s)  # noqa: E731
    td = "destroy b;"
    if unit == "fn":
        return (HAND_HEAD + f"fn g{caps(ucaps)}(x: {fty}) -> Int {{ {body} }}\n"
                + main + f"let v = {wrap(f'g{args(ucaps)}({farg})')}; {td} v }}\n")
    if unit == "glue":
        return (HAND_HEAD + f"struct SG: destruct {{ h: {fty} }} drop {{ let z = {{ {body} }}; }}\n"
                + main + f"let sg = SG {{ h: {farg} }}; destroy sg; {td} 0 }}\n")
    clauses = (f"tail poke() {{ {body} }}" if unit == "clause"
               else f"tail poke() {{ 0 }} finally {{ let z = {{ {body} }}; }}")
    inst = f"with c = HP{args(ucaps)}({farg}) {{ c.poke() }}"
    return (HAND_HEAD + f"handler HP{caps(ucaps)}(h: {fty}) for Poke {{ {clauses} }}\n"
            + main + f"let v = {wrap(inst)}; {td} v }}\n")


def hand_programs():
    progs = {}
    for hn, w, t, lv, u in itertools.product(HAND, HAND_WHAT, HAND_TO, HAND_LIVE, HAND_UNITS):
        s = hand_program(hn, w, t, lv, u)
        if s is not None:
            progs[f"fld-hand-{hn}-{w}-{t}-{lv}-{u}.w"] = s
    return progs


# Who writes (hole 7377, `just mutate-set` mutant 78277 of
# R-loan-received-closure-handed-shared-writer, seed 2): the payload's `&mut` written, or only
# read, by code the unit runs at a depth: name -> (a statement before the unit's closure, the
# unit's statements), over the received place `{x}`, the payload's `&mut` place `{e}` and the
# helpers' capability arguments `{a}`. Program `wr-<handle>-<unit>-<writer>-<obs>`.
WRITERS = {
    # the unit's body itself: the place, a copy (the existing rows' `w`, `copy`)
    "dir": ("", "*{e} = 5;"),
    "dcp": ("", "let q = {e}; *q = 5;"),
    # a callee handed `{x}` (the handing rule, decision 6724; `Lands::Callee`, decision 7340)
    # writing through the place, through a copy, or handing the `&mut` value to `mzs1` (the
    # witness's `rdx`: a callee of the callee writes); each again one and two calls deeper
    "c1": ("", "w1{a}({x});"),
    "c1q": ("", "w1q{a}({x});"),
    "c1v": ("", "w1v{a}({x});"),
    "c2": ("", "w2{a}({x});"),
    "c2q": ("", "w2q{a}({x});"),
    "c2v": ("", "w2v{a}({x});"),
    "c3": ("", "w3{a}({x});"),
    "c3v": ("", "w3v{a}({x});"),
    # a callee handed another shared borrow reaching the `&mut`, a reborrow of the handle
    "hnd": ("", "let y = &*{x}; w1v{a}(y);"),
    # a callee handed the unit's capture by `&mut`: the payload's `&mut` copied out before the
    # closure (`let q = {e}`), `&mut q` handed to a writer through it or through `*m`'s copy.
    # (An `&mut` of a copy of the handle's borrow is no writer: under `&mut &Rc[_] S2` every
    # write through the payload is R-Loan in the callee, decision 7263's exit.)
    "mcap": ("let q = {e};", "wmm(&mut q);"),
    "mcapq": ("let q = {e};", "wmv(&mut q);"),
    # a closure called by name inside the unit's, writing directly or through a callee's callee
    "knd": ("", "let k = || -> Unit {{ *{e} = 5 }}; k();"),
    "knv": ("", "let k = || -> Unit {{ w1v{a}({x}) }}; k();"),
    # a capability's op whose clause writes (heap handles: `Pk`'s parameter names `heap`)
    "op": ("", "c.pk({x});"),
    "opq": ("", "c.pq({x});"),
    # readers, the precision guard at every depth (A-loan-received-closure-handed-shared-reader)
    "r1": ("", "r1{a}({x});"),
    "r1v": ("", "r1v{a}({x});"),
    "r2": ("", "r2{a}({x});"),
    "r2v": ("", "r2v{a}({x});"),
    "r3": ("", "r3{a}({x});"),
    "rkn": ("", "let k = || -> Unit {{ r1v{a}({x}) }}; k();"),
    "rm": ("let q = {e};", "rmm(&mut q);"),
}
WR_HANDLES = ("rc", "gen", "ref", "rr", "fld")
WR_UNITS = ("fn", "handed", "byname", "dyn")
WR_OBSS = ("after", "caller")


def writer_helpers(gty, pt, gen, cs, a, used):
    """The helpers `WRITERS` call, over handle type `gty` whose payload place over `X` is `pt`:
    those statement `used` names and those they call, so a helper another row needs (one
    `& &Rc[_] S2` refuses) never stands in a row that does not call it."""
    P = lambda y: pt.replace("X", y)  # noqa: E731
    sig = lambda n: f"fn {n}{gen}{cs}(y: {gty}) -> Unit"  # noqa: E731
    defs = {
        "wmm": ("fn wmm(m: &mut &mut Int) -> Unit", "**m = 5"),
        "wmv": ("fn wmv(m: &mut &mut Int) -> Unit", "mzs1(*m, 5)"),
        "rmm": ("fn rmm(m: &mut &mut Int) -> Unit", "let t = **m;"),
        "w1": (sig("w1"), f"*{P('y')}.r = 5"),
        "w1q": (sig("w1q"), f"let q = {P('y')}.r; *q = 5"),
        "w1v": (sig("w1v"), f"mzs1({P('y')}.r, 5)"),
        "w2": (sig("w2"), f"w1{a}(y)"),
        "w2q": (sig("w2q"), f"w1q{a}(y)"),
        "w2v": (sig("w2v"), f"w1v{a}(y)"),
        "w3": (sig("w3"), f"w2{a}(y)"),
        "w3v": (sig("w3v"), f"w2v{a}(y)"),
        "r1": (sig("r1"), f"let t = *{P('y')}.r;"),
        "r1v": (sig("r1v"), f"let t = rd({P('y')}.r);"),
        "r2": (sig("r2"), f"r1{a}(y)"),
        "r2v": (sig("r2v"), f"r1v{a}(y)"),
        "r3": (sig("r3"), f"r2{a}(y)"),
    }
    calls = lambda s: set(re.findall(r"\b([a-z0-9]+)(?:\[[^]]*\])?\(", s)) & set(defs)  # noqa: E731
    need, todo = set(), list(calls(used))
    while todo:
        n = todo.pop()
        if n not in need:
            need.add(n)
            todo.extend(calls(defs[n][1]))
    return "".join(f"{s} {{ {b} }}\n" for n, (s, b) in defs.items() if n in need)


def writer_program(hn, unit, w, obs):
    """Handle `hn` received by `unit`, whose code writes (or reads) as `WRITERS[w]` says; `fld`
    is a handler state field `h: &Rc[heap] S2` reached from a tail clause (`fn`: the clause
    itself; `handed`, `byname`: a closure there capturing a copy of `self.h`); `dyn` a `dyn`
    literal given `&mut rb`, `rb` the borrow of the handle (decision 7263's exit), `*x` its
    place (no `gen`: the literal would need `pn` in its row)."""
    heap = hn in ("rc", "rr", "fld")
    if w.startswith("op") and (not heap or unit == "dyn"):
        return None
    if (hn == "fld" and unit == "dyn") or (hn == "gen" and unit == "dyn"):
        return None
    ty, pt, setup, arg, td, region, ucaps, mcaps = H["rc" if hn == "fld" else hn]
    gen = "<r: region>" if region else ""
    gty = ty.replace("[R]", "[r]")
    lty = ty.replace("[R]", f"[{region}]") if region else ty
    a = args(ucaps)
    used = "".join(WRITERS[w]).replace("{a}", "")
    pre = HEAD + writer_helpers(gty, pt, gen, caps(ucaps), a, used)
    opcaps = []
    if w.startswith("op"):
        pre += (f"effect Pk {{ tail op pk(y: {ty}) -> Unit; tail op pq(y: {ty}) -> Unit; }}\n"
                f"handler HPk for Pk {{ tail pk(y: {ty}) {{ mzs1({pt.replace('X', 'y')}.r, 5) }} "
                f"tail pq(y: {ty}) {{ let q = {pt.replace('X', 'y')}.r; *q = 5 }} }}\n")
        opcaps = ["c: Pk"]
    x = {"fld": "hh", "dyn": "(*x)"}.get(hn if hn == "fld" else unit, "x")
    e = pt.replace("X", x) + ".r"
    before, st = (s.format(x=x, e=e, a=a) for s in WRITERS[w])
    if unit == "handed":
        st = f"{before} run0(|| -> Unit {{ {st} }});"
    elif unit == "byname":
        st = f"{before} let g0 = || -> Unit {{ {st} }}; g0();"
    else:
        st = f"{before} {st}"
    hold = (f"let cb = {arg}; ", f" let u = *{pt.replace('X', 'cb')}.r;") \
        if obs == "caller" else ("", "")
    res = f"*{e}" if obs == "after" else "0"
    body = f"{st} {res}"
    mc = list(dict.fromkeys(mcaps))

    def main(call, extra="", post=""):
        inner = f"{setup} {hold[0]}{extra}let v = {call};{post}{hold[1]} {td} v"
        if opcaps:
            inner = f"with c = HPk {{ {inner} }}"
        return f"fn main{caps(mc)}() -> Int {{ {inner} }}\n"

    if hn == "fld":
        res = "*(*self.h).r" if obs == "after" else "0"
        cp = "[c: Pk]" if opcaps else ""
        return (pre + "effect Poke { tail op poke() -> Int; }\n"
                f"handler HP{cp}(h: {ty}) for Poke {{ tail poke() {{ let hh = self.h; {st} {res} }} }}\n"
                + main(f"with c0 = HP{'[c]' if opcaps else ''}({arg}) {{ c0.poke() }}"))
    if unit == "dyn":
        mc = mc if "al: Alloc" in mc else mc + ["al: Alloc"]
        hold = ("", f" let u = *{pt.replace('X', 'rb')}.r;") if obs == "caller" else ("", "")
        lit = f"let rb = {arg}; let d = dyn[al] |x: &mut {lty}| -> Int {{ {body} }}; "
        return pre + main("d(&mut rb)", lit, " destroy[al] d;")
    um = list(ucaps) + opcaps
    return (pre + f"fn f{gen}{caps(um)}(x: {gty}) -> Int {{ {body} }}\n"
            + main(f"f{args(um)}({arg})"))


def writer_programs():
    progs = {}
    for hn, u, w, o in itertools.product(WR_HANDLES, WR_UNITS, WRITERS, WR_OBSS):
        s = writer_program(hn, u, w, o)
        if s is not None:
            progs[f"wr-{hn}-{u}-{w}-{o}.w"] = s
    return progs


def programs():
    progs = {}
    for hn in list(H) + ["lock", "state"]:
        for u, lv, t, o in itertools.product(UNITS, LEAVES, THRUS, OBSS):
            s = program(hn, u, lv, t, o)
            if s is not None:
                progs[f"{hn}-{u}-{lv}-{t}-{o}.w"] = s
    # The write forms (decision 7330), each over one handle of each family and every unit.
    for hn, u, t, o in itertools.product(FORM_HANDLES, UNITS, FORMS, FORM_OBSS):
        s = program(hn, u, "copy", t, o)
        if s is not None:
            progs[f"{hn}-{u}-copy-{t}-{o}.w"] = s
    # What the state field is (decision 7369): `fld-<holder>-<mut><recv>-<unit>-<leave>-<form>-<obs>`.
    progs.update(field_programs())
    # What a unit hands on of a state field (decision 7374): `fld-hand-<holder>-<what>-<to>-<live>-<unit>`.
    progs.update(hand_programs())
    # Who writes (hole 7377): `wr-<handle>-<unit>-<writer>-<obs>`.
    progs.update(writer_programs())
    return progs


def main():
    if len(sys.argv) != 3 or sys.argv[1] != "--emit":
        sys.exit("usage: routes.py --emit DIR")
    os.makedirs(sys.argv[2], exist_ok=True)
    for n, s in programs().items():
        with open(os.path.join(sys.argv[2], f"handle-copy-{n}"), "w") as fh:
            fh.write(s)


if __name__ == "__main__":
    main()
