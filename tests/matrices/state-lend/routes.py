#!/usr/bin/env python3
"""Route matrix of design decision 84, the state-lend kernel (docs/research/state-lend-kernel.md;
the hunt's families D, D2 and D3, /var/tmp/r7600/HDHunt/famd.py): a reborrow through a state
field's `&mut` takes the path it was reached by. An op result that reaches its storage from a
field only through fields, `&mut` and `Box` derefs borrows the instance's state (R-Loan clause 3;
R-HandOut clause 4 on the op's declaration), so it does not outlive the `with` (R-Escape) and a
later use of the capability that may enter the instance exclusively conflicts with it while it
lives (R-Loan). Past an `&` it keeps the target's origins. Master accepted the result past the
`with` and past another clause entry, and a `finally` or another clause then wrote (or freed)
what it points to.

Subject rules: R-Escape R-HandOut R-Loan R-SharedState R-Store

usage: routes.py --emit DIR (writes DIR/state-lend-<row>.w); `just matrices state-lend` checks
every program and runs the monitors over the accepted ones (scripts/matrices.py,
tests/matrices/list.txt).

Four families. Program `<recv>-<field>-<pay>-<out>-<who>-<rd>.w`, every handler
`HP(mut h: F) for Pk` with op `peek() -> &Int` lending `&` of the payload P that a place PP
reaches from `self.h`, op `look() -> Int` reading nothing, and the instance built on a fresh
`&mut`:
  recv   `x` exclusive receiver, `s` `shared`.
  field  F and PP: `m` `&mut P` (`*self.h`); `ms` `&mut S`, `struct S: forget { r: &mut P }`
         (`*(*self.h).r`); `bm` `Box[heap] &mut P` (`**self.h`, destroyed in `finally`). The
         shared-path twins, whose results keep the target's origins: `qm` `&&mut P`
         (`**self.h`); `mq` `&mut &P` (`**self.h`); `q` `&P` (`*self.h`).
  pay    P: `i` `Int` (the write `PP = 5`, which frozen-referent sees); `b` `Box[heap] Int`
         (`let b = new[al] (7); replace(&mut PP, b)` and the old box destroyed, which
         object-liveness sees; allocated first, since `replace(&mut *(*self.h).r, new[al] (7))`
         enters `al` under the `&mut` argument, R-Loan at master and the tip alike);
         the result is `&PP` or `&*PP`.
  out    how the result `p` leaves `peek`: `ret` bare, and returned from the `with` (where the
         read follows the writer); `kept` across a second op `c.look()`; `st` stored in
         `W { r: &Int }`; `id` through `fn id(x: &Int) -> &Int`; `cb` handed with a callback
         to `fn via(r: &Int, g: fn() -> Unit) -> Int`, which runs `g` and reads `*r` (the
         in-body writer runs in `g`).
  who    the writer of PP: `none` (read-only); `fin` `finally`; `kfin` a closure in `finally`,
         called by name; `cl` another clause `poke()`; `hand` `poke()` hands `&mut self.h` to a
         writer callee `wx`; `cap` the body hands `c` to `fn wc[k: Pk]()`, which performs
         `poke()`; `inst` the body installs `HW(c.get())` (`get() -> &mut P` lending `&mut PP`)
         and performs its `set()`, which writes through its own state. The twins take `none`
         only: nothing writes through a shared path. Not drawn: `cl`, `hand`, `cap`, `inst`
         under `s` (a `shared` receiver's clauses write nothing through its state's `&mut`s,
         W-Type clause 15), and `inst` under `cb` (a handed closure installing over `c.get()`
         is W-ClosureBorrow).
  rd     `a` the result read after the writer (out of the `with` under `fin`/`kfin`, where every
         `out` leaves it, and under `ret`); `b` read before it and never after (`via` reads
         before running `g`), the result kept inside the `with`.

Program `arg-<recv>-<pay>-<arg>-<who>-<use>.w` (the hunt's HOLE-A and HOLE-C): `HP(mut h: &mut P)`
lending `&*self.h` (`&**self.h`), built on an `&mut` named outside it:
  arg    `fresh` `HP(&mut n)`; `loc` `let r = &mut n`, `HP(r)`; `cp` the same, a copy
         `let r2 = r` the outside's; `sfld` `HP(s.m)`, `s = Hd { m: &mut n }`; `fnp` inside
         `fn g(r: &mut P) -> Int`, `HP(r)`.
  who    `none`, `fin`, `cl` as above; through the outside `&mut` R (`r`, `r2`, `s.m`, `&mut n`):
         `ow` `*R = 5` (`n = 5`) or `replace(R, b2)`; `oi` a second instance `HW(R)` whose op
         `set()` writes; `oy` an outer instance `HY(R)`, installed first, whose `linear wait()`
         writes before it resumes (two instances on copies of one `&mut`).
  use    `ia` the result read after the writer, in the `with`; `ib` read before it; `ret`
         returned from the `with`, the outside writer after it, then read.

Program `lend-<recv>-<pay>-<form>-<decl>-<who>-<use>.w` (the hunt's HOLE-B): the clause reads the
state's `&mut` by value, instance on `&mut n`:
  form   `bor` `&*self.h` (the control); `loc` `let r = self.h; &*r`; `fn` `rb(self.h)`,
         `fn rb(x: &mut P) -> &Int`; `get` op `get() -> &mut P` returning `self.h`, the body
         reborrowing `&*m`. `&**` for a `Box` payload throughout.
  decl   `ref` `-> &Int` (`get`: `-> &mut P`); `emp` `-> &{} Int` (`-> &mut {} P`); `rai` a
         `raise op stop() -> !` whose clause value is the `with`'s; `out` `stash(out: &mut &Int)`
         storing it into the body's `p`.
  who    `none`, `fin`, `cl`; use as for `arg`.
Not drawn: `loc`, `fn`, `get` under `s` (copying the state's `&mut` out of a `shared` receiver's
state is W-Type clause 15), `get` with `rai`/`out`, `rai` other than under `ret` with `none` or
`fin`, `fin` with `ia` and `none` with `ib`.

Program `own-<recv>-<pay>-<taker>-<who>-<rd>.w` (decision 8050, found by proof, decision 8012):
`HP(mut h: P)` lending `&self.h` (`&*self.h`), the result taken in `finally`:
  taker  `own` `finally[c]`'s `c.peek()`; `call` `get[c]()`, `fn get[k: Pk]() -> &Int`;
         `inner` `t.go()` of `TI[c]`, whose `go()` returns `r.peek()` of its Δ_inst; `outer`
         `r.peek()` in the `finally` of `TO[c]`, an inner instance over the outer one, which
         writes its own `self.y` (the result is the outer instance's: nothing it lends is written).
  who    the writer of the state the result borrows (`self.h`; `self.y` under `outer`): `none`,
         `fin` a write in `finally`, `kfin` a closure in it called by name, `hand` `wx(&mut ..)`,
         `inst` an instance `HW(&mut ..)` whose op `set()` writes, `cl` `c.poke()` (not under
         `s` or `outer`).
  rd     `a` the result read after the writer, `b` before it.
156 programs. Master `18bb4898`: 24 a HOLE (12 frozen-referent, 12 object-liveness: `own`,
`call` and `inner` under `fin`, `kfin` and, with an `Int` payload, `hand` and `inst`), every
`outer` row accepted and quiet; the fix closes the 24 and costs 12 PRECISION rows, the `shared`
receiver's `Int` ones, which monitors do not see and whose `&self.h` twin weir rejects alike.
Since design decision 87 (R-SharedState clause 8) a `shared` receiver's clause borrows no `mut`
field, so `HP`'s `peek()` under `s` is refused at `&self.h` (`&*self.h`) whatever takes the
result: of the 72 `own-s` rows `c068a9f1d` accepted 38, quiet (PRECISION), and the checker now
accepts none.

1192 programs, 7.5 CPU-s cold on 4 cpus at `93671a798` (no gate sample). Master `7fe277dc`:
998 accepted, 284 a HOLE (168 object-liveness, 116 frozen-referent). The first family, 708
programs: master accepts 590, 132 a HOLE: every `fin`/`kfin` row with `rd` `a` of the `&mut`
fields but the `Int` ones `kept` across `look()` (frozen-referent's freeze lapses once the
instance enters another clause), and `cl`/`cap` with a `Box` payload outside `cb`; `arg`, 290:
214 accepted, 78 a HOLE; `lend`, 194: every one accepted, 74 a HOLE. The kernel at `93671a798`
accepts 359 + 130 + 28: 260 closed (132, 54, 74), 221 PRECISION (99, 30, 92: a second op
`look()` while the result lives; a result kept past the `with` with no writer; an `Int` written
by another clause, which frozen-referent does not see; `-> &{} Int` and a `raise` value lending
the state, R-HandOut; an `out` store of it, R-Store), 0 gained, and 24 HOLE, every one listed
in tests/matrices/known-holes.txt (decision 7810): `fnp` with `ow`/`oi`/`oy`, and `oy` on
`loc`/`cp`/`sfld`, under `ia`.
"""
import itertools, os, re, sys

RECVS = ("x", "s")
# name -> (field type over P, PP over the root R, main's setup, the argument, owned)
FIELDS = {
    "m": ("&mut {P}", "*{R}", "", "&mut n", False),
    "ms": ("&mut S", "*(*{R}).r", "let s0 = S { r: &mut n };", "&mut s0", False),
    "bm": ("Box[heap] &mut {P}", "**{R}", "", "new[al] (&mut n)", True),
    "qm": ("&&mut {P}", "**{R}", "let m0 = &mut n;", "&m0", False),
    "mq": ("&mut &{P}", "**{R}", "let r0 = &n;", "&mut r0", False),
    "q": ("&{P}", "*{R}", "", "&n", False),
}
TWINS = ("qm", "mq", "q")
PAYS = {"i": "Int", "b": "Box[heap] Int"}
OUTS = ("ret", "kept", "st", "id", "cb")
WHOS = ("none", "fin", "kfin", "cl", "hand", "cap", "inst")
RDS = ("a", "b")


def write(pay, pp):
    if pay == "i":
        return f"{pp} = 5;"
    return f"let b = new[al] (7); let o = replace(&mut {pp}, b); destroy[al] o;"


def program(recv, field, pay, out, who, rd):
    if field in TWINS and who != "none":
        return None
    # A `shared` receiver's clauses write nothing through its state's `&mut`s (W-Type clause
    # 15); a handed closure installing an instance over `c.get()` is W-ClosureBorrow.
    if (recv == "s" and who in ("cl", "hand", "cap", "inst")) or (out == "cb" and who == "inst"):
        return None
    P = PAYS[pay]
    fty, ppf, setup, arg, owned = FIELDS[field]
    fty = fty.format(P=P)
    pp = ppf.format(R="self.h")
    res = f"&{pp}" if pay == "i" else f"&*{pp}"
    heads = []
    if field == "ms":
        heads.append(f"struct S: forget {{ r: &mut {P} }}")
    if out == "st":
        heads.append("struct W: forget { r: &Int }")
    if out == "id":
        heads.append("fn id(x: &Int) -> &Int { x }")
    if out == "cb":
        heads.append("fn via(r: &Int, g: fn() -> Unit) -> Int { "
                     + ("g(); *r }" if rd == "a" else "let u = *r; g(); u }"))
    ops = ["tail op peek() -> &Int;", "tail op look() -> Int;"]
    clauses = [f"tail peek() {{ {res} }}", "tail look() { 0 }"]
    drop = "let z = self.h; destroy[al] z;" if owned else ""
    fin = drop
    x = ""  # the body's writer statement
    if who == "fin":
        fin = f"{write(pay, pp)} {drop}"
    elif who == "kfin":
        fin = f"let k = || -> Unit {{ {write(pay, pp)} }}; k(); {drop}"
    elif who in ("cl", "cap"):
        ops.append("tail op poke() -> Unit;")
        clauses.append(f"tail poke() {{ {write(pay, pp)} }}")
        x = "c.poke();" if who == "cl" else "wc[c]();"
        if who == "cap":
            heads.append("fn wc[k: Pk]() -> Unit { k.poke() }")
    elif who == "hand":
        ops.append("tail op poke() -> Unit;")
        cap = "[al]" if pay == "b" or owned else ""
        clauses.append(f"tail poke() {{ wx{cap}(&mut self.h); }}")
        caps = "[al: Alloc[heap]]" if pay == "b" else ""
        heads.append(f"fn wx{caps}(y: &mut {fty}) -> Unit {{ {write(pay, ppf.format(R='(*y)'))} }}")
        if not caps:
            clauses[-1] = "tail poke() { wx(&mut self.h); }"
    elif who == "inst":
        ops.append(f"tail op get() -> &mut {P};")
        clauses.append(f"tail get() {{ &mut {pp} }}")
        hcap = ("[al: Alloc[heap]]", "[al]") if pay == "b" else ("", "")
        heads.append("effect Wr { tail op set() -> Unit; }")
        heads.append(f"handler HW{hcap[0]}(mut g: &mut {P}) for Wr "
                     f"{{ tail set() {{ {write(pay, '*self.g')} }} }}")
        x = f"with d = HW{hcap[1]}(c.get()) {{ d.set() }};"
    attr = " shared" if recv == "s" else ""
    hbody = " ".join(clauses) + (f" finally {{ {fin} }}" if fin else "")
    hneeds = re.search(r"\bal\b", hbody.replace("al:", "")) is not None
    hcaps, hargs = ("[al: Alloc[heap]]", "[al]") if hneeds else ("", "")
    heads.append(f"effect Pk {{ {' '.join(ops)} }}")
    heads.append(f"handler HP{hcaps}(mut h: {fty}) for Pk{attr} {{ {hbody} }}")
    w = f"with c = HP{hargs}({arg})"
    take = {"st": "let p = W { r: c.peek() };", "id": "let p = id(c.peek());"}.get(
        out, "let p = c.peek();")
    if out == "kept":
        take += " let t = c.look();"
    read = "*p.r" if out == "st" else "*p"
    escapes = rd == "a" and (who in ("fin", "kfin") or out == "ret")
    if escapes:
        if who in ("fin", "kfin"):
            carrier = {"ret": "c.peek()", "kept": "let p = c.peek(); let t = c.look(); p",
                       "st": "W { r: c.peek() }", "id": "id(c.peek())", "cb": "c.peek()"}[out]
        else:
            carrier = f"let p = c.peek(); {x} p"
        after = "via(p, || -> Unit { () })" if out == "cb" else read
        body = f"let p = {w} {{ {carrier} }}; let v = {after};"
    else:
        if out == "cb":
            inner = f"{take} via(p, || -> Unit {{ {x or '()'} }})"
        elif rd == "a":
            inner = f"{take} {x} {read}"
        else:
            inner = f"{take} let u = {read}; {x} u"
        body = f"let v = {w} {{ {inner} }};"
    init = "let n = 0;" if pay == "i" else "let n = new[al] (1);"
    tear = "destroy[al] n;" if pay == "b" else ""
    full = " ".join(s for s in (init, setup, body, tear) if s)
    mcaps = "[al: Alloc]" if re.search(r"\bal\b", full) else ""
    return "\n".join(heads) + f"\nfn main{mcaps}() -> Int {{ {full} v }}\n"


def caps(text, kind="Alloc[heap]"):
    """`([al: <kind>], [al])` when `text` names `al`, else empty."""
    if re.search(r"\bal\b", text.replace("al:", "")):
        return f"[al: {kind}]", "[al]"
    return "", ""


def arg_program(recv, pay, arg, who, use):
    """Family `arg`: the instance built on an `&mut` that code outside it still names."""
    if recv == "s" and who == "cl":
        return None
    if (who == "fin" and use == "ia") or (who == "none" and use == "ib"):
        return None
    P = PAYS[pay]
    pp = "*self.h"
    res = f"&{pp}" if pay == "i" else f"&*{pp}"
    heads = []
    if arg == "sfld":
        heads.append(f"struct Hd: forget {{ m: &mut {P} }}")
    A, R, setup = ARGS[arg]
    ops, clauses, fin = ["tail op peek() -> &Int;"], [f"tail peek() {{ {res} }}"], ""
    x = ""
    if who == "fin":
        fin = write(pay, pp)
    elif who == "cl":
        ops.append("tail op poke() -> Unit;")
        clauses.append(f"tail poke() {{ {write(pay, pp)} }}")
        x = "c.poke();"
    elif who == "ow":
        if pay == "i":
            x = "n = 5;" if arg == "fresh" else f"*{R} = 5;"
        else:
            x = f"let b2 = new[al] (7); let o = replace({R}, b2); destroy[al] o;"
    elif who == "oi":
        wc, wa = caps(write(pay, "*self.g"))
        heads.append("effect Wr { tail op set() -> Unit; }")
        heads.append(f"handler HW{wc}(mut g: &mut {P}) for Wr "
                     f"{{ tail set() {{ {write(pay, '*self.g')} }} }}")
        x = f"with d = HW{wa}({R}) {{ d.set() }};"
    elif who == "oy":
        yc, ya = caps(write(pay, "*self.q"))
        heads.append("effect Y { linear op wait() -> Unit; }")
        heads.append(f"handler HY{yc}(mut q: &mut {P}) for Y "
                     f"{{ linear wait() cont k {{ {write(pay, '*self.q')} resume k(()) }} }}")
        x = "y.wait();"
    attr = " shared" if recv == "s" else ""
    hbody = " ".join(clauses) + (f" finally {{ {fin} }}" if fin else "")
    hc, ha = caps(hbody)
    heads.append(f"effect Pk {{ {' '.join(ops)} }}")
    heads.append(f"handler HP{hc}(mut h: &mut {P}) for Pk{attr} {{ {hbody} }}")
    w = f"with c = HP{ha}({A})"
    inside = x if who == "cl" else ""
    outside = x if who in ("ow", "oi", "oy") else ""
    if use == "ret":
        body = f"let p = {w} {{ let p = c.peek(); {inside} p }}; {outside} *p"
    elif use == "ia":
        body = f"{w} {{ let p = c.peek(); {x} *p }}"
    else:
        body = f"{w} {{ let p = c.peek(); let u = *p; {x} u }}"
    if who == "oy":
        body = f"with y = HY{ya}({R}) {{ {body} }}"
    body = f"let v = {{ {body} }};"
    init = "let n = 0;" if pay == "i" else "let n = new[al] (1);"
    tear = "destroy[al] n;" if pay == "b" else ""
    if arg == "fnp":
        gc, ga = caps(body)
        heads.append(f"fn g{gc}(r: &mut {P}) -> Int {{ {body} v }}")
        full = " ".join(s for s in (init, f"let v = g{ga}(&mut n);", tear) if s)
    else:
        full = " ".join(s for s in (init, setup, body, tear) if s)
    mc = caps(full, "Alloc")[0]
    return "\n".join(heads) + f"\nfn main{mc}() -> Int {{ {full} v }}\n"


def lend_program(recv, pay, form, decl, who, use):
    """Family `lend`: the clause reads the state's `&mut` by value before lending through it."""
    # A `shared` receiver's clause copying its state's `&mut` out is W-Type (clause 15).
    if (form == "get" and decl not in ("ref", "emp")) or (recv == "s" and form != "bor"):
        return None
    if decl == "rai" and (who == "cl" or use != "ret"):
        return None
    if (recv == "s" and who == "cl") or (who == "fin" and use == "ia") or (
            who == "none" and use == "ib"):
        return None
    P = PAYS[pay]
    d = "*" if pay == "i" else "**"
    heads = []
    if form == "fn":
        heads.append(f"fn rb(x: &mut {P}) -> &Int {{ &{d}x }}")
    pre, e = {"bor": ("", f"&{d}self.h"), "loc": ("let r = self.h; ", f"&{d}r"),
              "fn": ("", "rb(self.h)"), "get": ("", "self.h")}[form]
    origin = "{} " if decl == "emp" else ""
    if form == "get":
        ops = [f"tail op get() -> &mut {origin}{P};"]
        clauses = [f"tail get() {{ {e} }}"]
        take = f"let m = c.get(); let p = &{d[1:]}*m;"
    elif decl in ("ref", "emp"):
        ops = [f"tail op peek() -> &{origin}Int;"]
        clauses = [f"tail peek() {{ {pre}{e} }}"]
        take = "let p = c.peek();"
    elif decl == "rai":
        ops = ["raise op stop() -> !;"]
        clauses = [f"raise stop() {{ {pre}{e} }}"]
        take = None
    else:
        ops = ["tail op stash(out: &mut &Int) -> Unit;"]
        clauses = [f"tail stash(out: &mut &Int) {{ {pre}*out = {e} }}"]
        take = "c.stash(&mut p);"
    fin, x = "", ""
    if who == "fin":
        fin = write(pay, "*self.h")
    elif who == "cl":
        ops.append("tail op poke() -> Unit;")
        clauses.append(f"tail poke() {{ {write(pay, '*self.h')} }}")
        x = "c.poke();"
    attr = " shared" if recv == "s" else ""
    hbody = " ".join(clauses) + (f" finally {{ {fin} }}" if fin else "")
    hc, ha = caps(hbody)
    heads.append(f"effect Pk {{ {' '.join(ops)} }}")
    heads.append(f"handler HP{hc}(mut h: &mut {P}) for Pk{attr} {{ {hbody} }}")
    w = f"with c = HP{ha}(&mut n)"
    setup = ""
    if decl == "rai":
        body = f"let p = {w} {{ c.stop() }}; let v = *p;"
    elif decl == "out":
        setup = "let z = 0; let p = &z;"
        if use == "ret":
            body = f"let t = {w} {{ {take} {x} }}; let v = *p;"
        elif use == "ia":
            body = f"let v = {w} {{ {take} {x} *p }};"
        else:
            body = f"let v = {w} {{ {take} let u = *p; {x} u }};"
    elif use == "ret":
        body = f"let p = {w} {{ {take} {x} p }}; let v = *p;"
    elif use == "ia":
        body = f"let v = {w} {{ {take} {x} *p }};"
    else:
        body = f"let v = {w} {{ {take} let u = *p; {x} u }};"
    init = "let n = 0;" if pay == "i" else "let n = new[al] (1);"
    tear = "destroy[al] n;" if pay == "b" else ""
    full = " ".join(s for s in (init, setup, body, tear) if s)
    mc = caps(full, "Alloc")[0]
    return "\n".join(heads) + f"\nfn main{mc}() -> Int {{ {full} v }}\n"


def own_program(recv, pay, taker, who, rd):
    """Family `own`: the result taken in `finally` through the instance's own capability or an
    outer one, the state the field itself (`mut h: P`)."""
    if (who == "cl" and (recv == "s" or taker == "outer")) or (who == "none" and rd == "b"):
        return None
    P = PAYS[pay]
    heads = []
    place = "self.y" if taker == "outer" else "self.h"
    if who == "fin":
        x = write(pay, place)
    elif who == "kfin":
        x = f"let k = || -> Unit {{ {write(pay, place)} }}; k();"
    elif who == "hand":
        wc, wa = caps(write(pay, "*y"))
        heads.append(f"fn wx{wc}(y: &mut {P}) -> Unit {{ {write(pay, '*y')} }}")
        x = f"wx{wa}(&mut {place});"
    elif who == "inst":
        wc, wa = caps(write(pay, "*self.g"))
        heads.append("effect Wr { tail op set() -> Unit; }")
        heads.append(f"handler HW{wc}(mut g: &mut {P}) for Wr "
                     f"{{ tail set() {{ {write(pay, '*self.g')} }} }}")
        x = f"with d = HW{wa}(&mut {place}) {{ d.set() }};"
    elif who == "cl":
        x = "c.poke();"
    else:
        x = ""
    res = "&self.h" if pay == "i" else "&*self.h"
    read = "let v = *p;"
    steps = f"{read} {x}" if rd == "b" else f"{x} {read}"
    drop = lambda f: f"let z = self.{f}; destroy[al] z;" if pay == "b" else ""
    take = {"own": "let p = c.peek();", "call": "let p = get[c]();",
            "inner": "let p = t.go();", "outer": "let p = r.peek();"}[taker]
    if taker == "call":
        heads.append("fn get[k: Pk]() -> &Int { k.peek() }")
    fin = f"{take} {steps}"
    if taker == "inner":
        heads.append("effect Go { tail op go() -> &Int; }")
        heads.append("handler TI[r: Pk](mut z: Int) for Go { tail go() { r.peek() } }")
        fin = f"with t = TI[c](0) {{ {fin} () }};"
    ops = ["tail op peek() -> &Int;"]
    clauses = [f"tail peek() {{ {res} }}"]
    if who == "cl":
        ops.append("tail op poke() -> Unit;")
        clauses.append(f"tail poke() {{ {write(pay, 'self.h')} }}")
    attr = " shared" if recv == "s" else ""
    init = "1" if pay == "i" else "new[al] (1)"
    if taker == "outer":
        hbody = " ".join(clauses) + (f" finally {{ {drop('h')} }}" if drop("h") else "")
        tbody = f"tail go() {{ 0 }} finally {{ {fin} {drop('y')} }}"
        tc = "[al: Alloc[heap], r: Pk]" if caps(tbody)[0] else "[r: Pk]"
        ta = "[al, c]" if caps(tbody)[0] else "[c]"
        heads.append("effect Go { tail op go() -> Int; }")
        heads.append(f"handler TO{tc}(mut y: {P}) for Go{attr} {{ {tbody} }}")
        body = f"with t = TO{ta}({init}) {{ t.go() }}"
    else:
        hbody = " ".join(clauses) + f" finally[c] {{ {fin} {drop('h')} }}"
        body = "0"
    hc, ha = caps(hbody)
    heads.append(f"effect Pk {{ {' '.join(ops)} }}")
    heads.append(f"handler HP{hc}(mut h: {P}) for Pk{attr} {{ {hbody} }}")
    full = f"let v = with c = HP{ha}({init}) {{ {body} }};"
    mc = caps(full, "Alloc")[0]
    return "\n".join(heads) + f"\nfn main{mc}() -> Int {{ {full} v }}\n"


# Family `arg`'s arguments: name -> (the argument, the `&mut` the outside writes through, setup)
ARGS = {
    "fresh": ("&mut n", "&mut n", ""),
    "loc": ("r", "r", "let r = &mut n;"),
    "cp": ("r", "r2", "let r = &mut n; let r2 = r;"),
    "sfld": ("s.m", "s.m", "let s = Hd { m: &mut n };"),
    "fnp": ("r", "r", ""),
}
AWHOS = ("none", "fin", "cl", "ow", "oi", "oy")
USES = ("ia", "ib", "ret")
FORMS = ("bor", "loc", "fn", "get")
DECLS = ("ref", "emp", "rai", "out")
LWHOS = ("none", "fin", "cl")
OTAKERS = ("own", "call", "inner", "outer")
OWHOS = ("none", "fin", "kfin", "hand", "inst", "cl")


def programs():
    out = {}
    for row in itertools.product(RECVS, FIELDS, PAYS, OUTS, WHOS, RDS):
        p = program(*row)
        if p:
            out["-".join(row) + ".w"] = p
    for row in itertools.product(RECVS, PAYS, ARGS, AWHOS, USES):
        p = arg_program(*row)
        if p:
            out["arg-" + "-".join(row) + ".w"] = p
    for row in itertools.product(RECVS, PAYS, FORMS, DECLS, LWHOS, USES):
        p = lend_program(*row)
        if p:
            out["lend-" + "-".join(row) + ".w"] = p
    for row in itertools.product(RECVS, PAYS, OTAKERS, OWHOS, RDS):
        p = own_program(*row)
        if p:
            out["own-" + "-".join(row) + ".w"] = p
    return out


def main():
    if len(sys.argv) != 3 or sys.argv[1] != "--emit":
        sys.exit("usage: routes.py --emit DIR")
    os.makedirs(sys.argv[2], exist_ok=True)
    for n, s in programs().items():
        with open(os.path.join(sys.argv[2], f"state-lend-{n}"), "w") as fh:
            fh.write(s)


if __name__ == "__main__":
    main()
