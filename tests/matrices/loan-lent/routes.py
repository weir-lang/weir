#!/usr/bin/env python3
"""Route matrix of the long-held loan (decision 7291, mutate-set finding 50870): a loan held for
something that outlives the statement, ended by a use the checker counts as ending it, then the
storage invalidated and the holder used.

Subject rules: R-Loan W-Type

usage: routes.py --emit DIR (writes DIR/loan-lent-<row>.w); `just matrices loan-lent` checks every program and runs
the monitors over the accepted ones (scripts/matrices.py, tests/matrices/list.txt). Results history:
spikes/r7100-loan/lent/.

Two families. `reg-*` (program `reg-holder-value-ender-order-inval-where-use`): an allocator with
a region of its own whose `alloc` makes the bytes a field reaches storage of the region
(`bytes_storage`, R-UnsafeScope clause 10), so the instance holds a loan of that place for its
life (`lend_to_region`, the loan with `lent` set):
  holder  where the bytes lie: `ref` `mut buf: &mut Slice u8` (the witness); `own` `mut buf:
          Bytes`; `refref` `&mut &mut Slice u8`; `sref` `&mut S`, the bytes a field of `S`; `smut`
          a struct field `R { m: &mut Slice u8, n: Int }` by value; `box` `&mut Box[s] Bytes`.
  value   which value holding an `&mut` the ender uses (`f` the field; `i` `*self.buf` of
          `refref`; `m`/`r` `self.r.m`/`self.r` of `smut`); `-` for enders taking none.
  ender   what may end the loan without writing: `none`; T3 (R-Loan clause 14, a value use)
          `copy` `let q = v`, `idt` passing it to a callee by value that returns it, `sink` one
          that discards it, `block` `let q = { v }` (a block returning it), `store` into a
          struct, `rel` into a struct with `drop` glue then destroyed (a release); T1 (a shared
          borrow) `s*` of the place, of a field beside it or of the field holding the `&mut`.
  order   `es` the ender before the `bytes_storage` statement (the witness), `se` after it.
  inval   `none`; `write` the place assigned; `wq` a write through the ender's copy (`*q`,
          `*hd.m`); `repl` `replace(&mut place, …)`; `callee` a callee assigning through an
          `&mut` of the place; `destroy` (box) the box replaced and the old one destroyed.
          Core W assigns through no `Box` (`**self.bx = …` is W-Type `cannot assign through`,
          e.g. `reg-box-0-none-es-write-alloc-one`): `box` has no `write` row (it is `repl`) and
          its `wq` is `replace(&mut **q, …)`.
  where   `alloc` the ender and the write in the clause that makes the storage; `free` in
          another clause (the instance's loan is held at every clause's entry).
  use     what uses the region after: `one` an `rc` through an arena (the witness); `two` two
          `alloc_ref`s read together; `re` a second arena after the first is destroyed.
`n-*` (program `n-holder-ender-inval-use`): other long holders, whose ended loan is carried to the
holder's next use (`report_ended_loan`): `with` an instance holding `&mut *p`; `res` a call result
held by a local; `rstr` by a struct; `rbox` by a box; `clo` a closure capture; `shres` a shared
result; `param` a parameter's entry loan (`& &Rc[heap] S2`). Enders as above on `p` (`&mut n`), or
`shn` `&n` / `shp` `&*p`; inval `wq`, `wp` `*p = 5`, `wn` `n = 5`; use `use` / `none`.

Decision 7293's four rows (`n-param-{copy,block,idt,store}-wq-use`) are closed by decision 7299.
"""
import itertools, os, sys

HEAD = """use std::alloc::{{bump_alloc}};
{items}struct Hd<T>: forget {{ m: T }}
struct Dn<T>: destruct {{ m: T }} drop {{ () }}
fn idt<T>(x: T) -> T {{ x }}
fn sink<T: forget>(x: T) -> Unit {{ forget x }}
fn put{n}(x: &mut Array[{n}] u8) -> Unit {{ *x = array_repeat(0u8, {n}) }}
"""

# holder: items, main caps, setup, with caps, argument, teardown, handler params, field, operand,
# place, size, values {key: (expr, type, write-through template)}, shared borrows {key: expr}
REG = {
    "ref": dict(items="", mcaps="", setup="let b: Array[16384] u8 = array_repeat(0u8, 16384);", wcaps="",
                arg="&mut b", teardown="", hparams="", field="mut buf: &mut Array[16384] u8",
                operand="&mut *self.buf", place="*self.buf", n=16384,
                values={"f": ("self.buf", "&mut Array[16384] u8", "*{x}")},
                shared={"sd": "&*self.buf", "sf": "&self.buf"}),
    "own": dict(items="", mcaps="", setup="", wcaps="", arg="array_repeat(0u8, 16384)", teardown="",
                hparams="", field="mut buf: Array[16384] u8", operand="&mut self.buf",
                place="self.buf", n=16384, values={}, shared={"sf": "&self.buf"}),
    "refref": dict(items="", mcaps="",
                   setup="let b: Array[16384] u8 = array_repeat(0u8, 16384); let pb = &mut b;", wcaps="",
                   arg="&mut pb", teardown="", hparams="", field="mut buf: &mut &mut Array[16384] u8",
                   operand="&mut **self.buf", place="**self.buf", n=16384,
                   values={"f": ("self.buf", "&mut &mut Array[16384] u8", "**{x}"),
                           "i": ("*self.buf", "&mut Array[16384] u8", "*{x}")},
                   shared={"sd": "&**self.buf", "si": "&*self.buf", "sf": "&self.buf"}),
    "sref": dict(items="struct S: forget { b: Array[16384] u8, n: Int }\n", mcaps="",
                 setup="let s0 = S { b: array_repeat(0u8, 16384), n: 0 };", wcaps="", arg="&mut s0",
                 teardown="", hparams="", field="mut s: &mut S", operand="&mut (*self.s).b",
                 place="(*self.s).b", n=16384, values={"f": ("self.s", "&mut S", "(*{x}).b")},
                 shared={"sd": "&(*self.s).b", "sn": "&(*self.s).n", "sf": "&self.s"}),
    "smut": dict(items="struct R: forget copy { m: &mut Array[16384] u8, n: Int }\n", mcaps="",
                 setup="let b: Array[16384] u8 = array_repeat(0u8, 16384);", wcaps="",
                 arg="R { m: &mut b, n: 0 }", teardown="", hparams="", field="mut r: R",
                 operand="&mut *self.r.m", place="*self.r.m", n=16384,
                 values={"m": ("self.r.m", "&mut Array[16384] u8", "*{x}"),
                         "r": ("self.r", "R", "*{x}.m")},
                 shared={"sd": "&*self.r.m", "sm": "&self.r.m", "sn": "&self.r.n",
                         "sr": "&self.r"}),
    "box": dict(items="", mcaps="[up: Alloc, fr: Free]",
                setup="let bb: Array[16384] u8 = array_repeat(0u8, 16384); let b = new[up] (bb);",
                wcaps="[up, fr]", arg="&mut b", teardown="destroy[fr] b;",
                hparams="<s: region>[up: Alloc[s], fr: Free[s]]",
                field="mut bx: &mut Box[s] Array[16384] u8", operand="&mut **self.bx",
                place="**self.bx", n=16384,
                values={"f": ("self.bx", "&mut Box[s] Array[16384] u8", "**{x}")},
                shared={"sd": "&**self.bx", "sb": "&*self.bx", "sf": "&self.bx"}),
}
VALUE_ENDERS = ("copy", "idt", "sink", "block", "store", "rel")
ORDERS = ("es", "se")
INVALS = ("none", "write", "wq", "repl", "callee", "destroy")
WHERES = ("alloc", "free")
USES = {
    "one": "let a = arena[al](); with a { let r = rc[a.alloc](5); destroy r; }; 0",
    "two": "let a = arena[al](); let r = alloc_ref(a, 5); let r2 = alloc_ref(a, 6); "
           "let v = *r +% *r2; destroy a; v",
    "re": "let a = arena[al](); let r = alloc_ref(a, 5); destroy a; let a2 = arena[al](); "
          "let r2 = alloc_ref(a2, 6); let v = *r2; destroy a2; v",
}


def ender(kind, e, t):
    """The ender statement over value `e` of type `t`, and the place prefix it leaves holding the
    `&mut` (`q`, `hd.m`), if any. The struct is `hd`, not `h`: the `n-with` rows' instance is `h`
    (W-Name refused every `n-with-store`/`rel` row for the clash)."""
    return {
        "none": ("", None),
        "copy": (f"let q = {e};", "q"),
        "idt": (f"let q = idt<{t}>({e});", "q"),
        "sink": (f"sink<{t}>({e});", None),
        "block": (f"let q = {{ {e} }};", "q"),
        "store": (f"let hd = Hd<{t}> {{ m: {e} }};", "hd.m"),
        "rel": (f"let hd = Dn<{t}> {{ m: {e} }}; destroy hd;", None),
    }[kind]


def reg_program(holder, value, end, order, inval, where, use):
    h = REG[holder]
    n = h["n"]
    fresh = f"array_repeat(0u8, {n})"
    if end in h["shared"]:
        if value != "-":
            return None
        stmt, x, wt = f"let w = {h['shared'][end]};", None, None
    elif end == "none":
        if value != "-":
            return None
        stmt, x, wt = "", None, None
    else:
        if value not in h["values"]:
            return None
        e, t, wt = h["values"][value]
        stmt, x = ender(end, e, t)
    if where == "free" and order != "es":
        return None
    inv = {
        "none": "",
        "write": f"{h['place']} = {fresh};" if holder != "box" else None,
        "wq": None if not x else (f"let old = replace(&mut {wt.format(x=x)}, {fresh});"
                                  if holder == "box" else f"{wt.format(x=x)} = {fresh};"),
        "repl": f"let old = replace(&mut {h['place']}, {fresh});",
        "callee": f"put{n}(&mut {h['place']});",
        "destroy": (f"let nb: Array[{n}] u8 = {fresh}; let old = replace(&mut *self.bx, new[up] (nb)); "
                    "destroy[fr] old;") if holder == "box" else None,
    }[inval]
    if inv is None or (end == "none" and inval == "none" and order == "se"):
        return None
    es = stmt if where == "alloc" and order == "es" else ""
    se = stmt if where == "alloc" and order == "se" else ""
    a_inv = inv if where == "alloc" else ""
    f_end = stmt if where == "free" else ""
    f_inv = inv if where == "free" else ""
    # The box's handler takes `up` and `fr` only where it replaces the box (R-UnusedCap).
    wcaps, hparams = h["wcaps"], h["hparams"]
    if holder == "box" and inval != "destroy":
        wcaps, hparams = "", "<s: region>"
    # `es` stands before the `unsafe` block holding `bytes_storage`, not inside it: there its
    # binder (`q`, `hd`) went out of scope before the `wq` write (W-Name refused every `es-wq`
    # row in `alloc`).
    return (HEAD.format(items=h["items"], n=n)
            + f"fn main{h['mcaps']}() -> Int {{\n    {h['setup']}\n"
            + f"    let res = with al = Bump{wcaps}({h['arg']}, 0usize) {{\n        {USES[use]}\n    }};\n"
            + f"    {h['teardown']}\n    res\n}}\n"
            + f"handler Bump{hparams}({h['field']}, mut used: usize) for Alloc {{\n"
            + f"    tail alloc(l: Layout) {{\n        {es}\n        let m = unsafe {{\n"
            + f"            mem_from_ptr(bump_alloc(bytes_storage({h['operand']}), &mut self.used, &l), l.size)\n"
            + f"        }};\n        {se}\n        {a_inv}\n        m\n    }}\n"
            + f"    tail free(p: Mem[_]) {{ {f_end} {f_inv} discard p }}\n"
            + "    tail resize(p: &mut Mem[_], l: Layout) { () }\n}\n")


NHEAD = """struct Hd<T>: forget { m: T }
struct Dn<T>: destruct { m: T } drop { () }
fn idt<T>(x: T) -> T { x }
fn sink<T: forget>(x: T) -> Unit { forget x }
fn pick(x: &mut Int) -> &mut Int { x }
fn peek(x: &Int) -> &Int { x }
struct S2: forget { r: &mut Int }
effect E { tail op get() -> Int; }
handler H(r: &mut Int) for E { tail get() { *self.r } }
"""
# holder: (caps, setup, body template with {B} the ender/inval statements and {U} the use, the
# use expression, the value `p` names, the place `n` names)
NHOLD = {
    "with": ("", "let n = 0; let p = &mut n;", "with h = H(&mut *p) {{ {B} {U} }}", "h.get()"),
    "res": ("", "let n = 0; let p = &mut n; let r = pick(&mut *p);", "{B} {U}", "*r"),
    "rstr": ("", "let n = 0; let p = &mut n; let r = Hd<&mut Int> { m: pick(&mut *p) };",
             "{B} {U}", "*r.m"),
    "rbox": ("[al: Alloc, fr: Free]", "let n = 0; let p = &mut n; let r = new[al] (pick(&mut *p));",
             "{B} let v = {U}; destroy[fr] r; v", "**r"),
    "clo": ("", "let n = 0; let p = &mut n; let r = &mut *p; let c = || -> Int { *r };",
            "{B} {U}", "c()"),
    "shres": ("", "let n = 0; let p = &mut n; let r = peek(&*p);", "{B} {U}", "*r"),
}
NENDERS = ("none", "copy", "idt", "sink", "block", "store", "rel", "shn", "shp")
NINVALS = ("none", "wq", "wp", "wn")


def n_program(holder, end, inval, use):
    if holder == "param":
        v, place, shared = "(**x).r", "*(**x).r", {"shp": "&*(**x).r", "shn": "&**x"}
    else:
        v, place, shared = "p", "*p", {"shp": "&*p", "shn": "&n"}
    if end in shared:
        stmt, x = f"let w = {shared[end]};", None
    else:
        stmt, x = ender(end, v, "&mut Int")
    inv = {"none": "", "wq": f"*{x} = 5;" if x else None, "wp": f"{place} = 5;",
           "wn": "n = 5;" if holder != "param" else None}[inval]
    if inv is None:
        return None
    if holder == "param":
        u = "*(**x).r" if use == "use" else "0"
        return (NHEAD + f"fn f(x: & &Rc[heap] S2) -> Int {{ {stmt} {inv} {u} }}\n"
                + "fn main[al: Alloc]() -> Int { let n = 0; let b = rc[al](S2 { r: &mut n }); "
                + "let rb = &b; let v = f(&rb); destroy b; v }\n")
    caps, setup, body, u = NHOLD[holder]
    body = body.format(B=f"{stmt} {inv}", U=u if use == "use" else "0")
    return NHEAD + f"fn main{caps}() -> Int {{ {setup} {body} }}\n"


def programs():
    progs = {}
    for holder, h in REG.items():
        values = ["-"] + list(h["values"])
        enders = ["none"] + list(VALUE_ENDERS) + list(h["shared"])
        for v, e, o, i, w, u in itertools.product(values, enders, ORDERS, INVALS, WHERES, USES):
            s = reg_program(holder, v, e, o, i, w, u)
            if s is not None:
                progs[f"reg-{holder}-{v.replace('-', '0')}-{e}-{o}-{i}-{w}-{u}.w"] = s
    for holder in list(NHOLD) + ["param"]:
        for e, i, u in itertools.product(NENDERS, NINVALS, ("use", "none")):
            s = n_program(holder, e, i, u)
            if s is not None:
                progs[f"n-{holder}-{e}-{i}-{u}.w"] = s
    return progs


def main():
    if len(sys.argv) != 3 or sys.argv[1] != "--emit":
        sys.exit("usage: routes.py --emit DIR")
    os.makedirs(sys.argv[2], exist_ok=True)
    for n, s in programs().items():
        with open(os.path.join(sys.argv[2], f"loan-lent-{n}"), "w") as fh:
            fh.write(s)


if __name__ == "__main__":
    main()
