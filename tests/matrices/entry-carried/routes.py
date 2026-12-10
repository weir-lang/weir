#!/usr/bin/env python3
"""Route matrix of hole 7279 (docs/agent/rules.md 42): a carrier stored into a holder, then the
holder used under a bound, where the unit that runs the carrier received the holder.

Subject rules: R-BoundSupply R-DropRow R-Envelope R-Escape R-GroundCharge R-HandOut R-Loan R-Residual R-Store

usage: routes.py --emit DIR (writes DIR/entry-carried-<row>.w); `just matrices entry-carried` checks every program and
runs the monitors over the accepted ones (scripts/matrices.py, tests/matrices/list.txt). Results history:
spikes/r7100-entry/carried/.

Dimensions (program name `store-stored-holder-use-act`):
  store   who puts the value `b` into the holder `v` before the use: `bi` a built-in in view
          (`buf_push`, `replace`); `put` a user function through `&mut H`; `put2` one through
          `&mut &mut H`; `clause` an op's clause through its `&mut H` parameter; `clo` a closure
          capturing `v`; `ret` a function returning the holder it built; `repl` a holder built
          aside and moved in by `replace`.
  stored  the carrier: `own` an arena over the user backing `Bk` (R-Owner clause 9's backings:
          `enters_backings`); `dyn` a `dyn` box, whose environment holds portable copies only
          (R-Dyn: it can capture no owner or capability, and a closure is no storable value,
          W-FnValue), so it carries nothing: the precision control of a `dyn` position.
  holder  `buf` a std `Buf` (`buf_pop` reads it: a call whose result is what the argument's
          referent holds); `opt` an `Option`; `field` a struct's `Option` field; `box` a
          `Box[_] Option` (`replace` reads them, a place read).
  use     the limited extent, and the unit that runs the carrier: `fmut` a callee `within B`
          taking `&mut H`, taking the value out and running it; `fmut2` one taking `&mut &mut
          H`; `fst` one taking a struct holding the `&mut H` by value; `fhelp` one handing its
          `&mut H` to an unbounded helper that does; `fval` one taking `H` by value and
          destroying it; `fref` one taking `&H` and running nothing (the precision control);
          `wdestroy` a `within B` block destroying the holder in view; `wtake` one taking the
          value out in view; `wpop` one handing `&mut v` to the helper; `whand` an unbounded
          callee handed `&mut v`, whose `within B` block hands it to the helper (out of view:
          R-BoundSupply clause 4); `env` a closure typed `fn(&mut H) -> Unit within B`; `lock` a
          `with_lock` on a mutex holding the holder, inside `within B`; `lockfn` a callee
          `within B` handed `&Mutex[H]`, whose `with_lock` callback takes the value out; `cl` an
          op's clause handed `&mut v`, calling a callee `within B` with it; `rt` a callee
          `within realtime` destroying `H` by value. (`spawn`, a `spawn_local` child whose
          `within B` block hands `&mut v` to the helper, is retired with same-thread children,
          decision 13272.)
  act     `ext` `LgF`'s and `Bk`'s clauses call a row-less extern (`foreign`) under `B = soft`,
          which excludes it (violating); `quiet` they do nothing (`soft`, admitted row);
          `wide` they call the extern under `B = wide`, which admits `foreign` (admitted bound).
"""
import itertools, os, re, sys

ACT = {"ext": ("poke(n); ()", "poke(1);", "soft"), "quiet": ("()", "", "soft"),
       "wide": ("poke(n); ()", "poke(1);", "wide")}

HEAD = """use std::buf::{{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::pop as buf_pop}};
extern "C" fn poke(a: Int) -> Int {{ a }}
effect Lg {{ tail op lg(n: Int) -> Unit; }}
handler LgF for Lg shared {{ tail lg(n: Int) {{ {act} }} }}
struct D: destruct {{ n: Int }} drop[l: Lg] {{ l.lg(self.n) }}
struct Q: forget copy {{ x: Int }}
handler Bk[up: Alloc] for Alloc region up {{ tail alloc(l: Layout) {{ {a} up.alloc(l) }} tail free(m: Mem[_]) {{ {a} up.free(m) }} tail resize(m: &mut Mem[_], l: Layout) {{ up.resize(m, l) }} }}
limit soft = names only {{Alloc, Free, Lg, Lock{extra}}} ground {{heap, block, halt, diverge}};
limit wide = names only {{Alloc, Free, Lg, Lock{extra}}} ground {{heap, block, halt, diverge, foreign}};
"""

# stored: type, statements making `b`, what runs `e`, how an old value `o` goes, after the use
STORED = {
    "own": ("Arena", "let b = arena[bk]();", "let y = alloc_ref(e, Q { x: 1 }); destroy e", "destroy o", ""),
    # A `dyn` box's environment holds portable copies only (R-Dyn): no owner or capability,
    # so it carries nothing; the precision control of a `dyn` position.
    "dyn": ("Box[_] dyn fn() -> Unit", "let b = dyn[al] || -> Unit { () };", "destroy e", "destroy o", ""),
}


class Holder:
    """A holder of `t`: its type, an empty value, a store of `x` into place `p` and a read
    taking the value out of place `p` (`p` a place expression, parenthesised)."""

    def __init__(self, kind, t, drop):
        self.kind, self.t, self.drop = kind, t, drop
        # A struct's fields name only `home` or `heap` (W-Name).
        self.items = f"struct Ho: destruct {{ o: Option<{heap(t)}> }}\n" if kind == "field" else ""

    def ty(self):
        return {"buf": f"Buf<{self.t}>[_]", "opt": f"Option<{self.t}>", "field": "Ho",
                "box": f"Box[_] Option<{self.t}>"}[self.kind]

    def empty(self):
        t = self.t
        return {"buf": f"buf_with_capacity<{t}>[al](1usize)", "opt": f"None<{t}>()",
                "field": f"Ho {{ o: None<{t}>() }}", "box": f"new[al] None<{t}>()"}[self.kind]

    def slot(self, p):
        return {"opt": p, "field": f"{p}.o", "box": f"*{p}"}[self.kind]

    def store(self, p, x):
        if self.kind == "buf":
            return f"buf_push<{self.t}>[al](&mut {p}, {x})"
        return (f"match replace(&mut {self.slot(p)}, Some<{self.t}>({x})) "
                f"{{ Some(o) => {{ {self.drop} }}, None => () }}")

    def take(self, p):
        if self.kind == "buf":
            return f"buf_pop<{self.t}>(&mut {p})"
        return f"replace(&mut {self.slot(p)}, None<{self.t}>())"


def heap(t):
    return t.replace("[_]", "[heap]")


def caps(text, extra=()):
    out = []
    for name, c in (("lk", "Lock"), ("al", "Alloc")):
        if re.search(rf"\b{name}\b", text) or name in extra:
            out.append(f"{name}: {c}")
    return out


def decl(cs):
    return "[" + ", ".join(cs) + "]" if cs else ""


def args(cs):
    return "[" + ", ".join(c.split(":")[0] for c in cs) + "]" if cs else ""


def fn(name, params, body, bound="", free=False):
    """A function item whose capabilities are those its text names (and an `Alloc`, serving
    `Free`, where it destroys storage in `_`: `free`, or in the region `free` names); returns
    (item, call head)."""
    cs = caps(body + params, ["al"] if free else ())
    if isinstance(free, str):
        cs = [f"al: Alloc[{free}]" if c == "al: Alloc" else c for c in cs]
    b = f" within {bound}" if bound else ""
    return f"fn {name}{decl(cs)}({params}) -> Unit{b} {{ {body} }}\n", f"{name}{args(cs)}"


def program(store, stored, holder, use, act):
    t, make, run, drop, after = STORED[stored]
    h = Holder(holder, t, drop)
    ht = h.ty()
    act_c, act_s, B = ACT[act]
    items = h.items
    takes = lambda p: f"match {h.take(p)} {{ Some(e) => {{ {run} }}, None => () }}"
    # A body destroying a `dyn` box, or a whole `Buf` or box, frees storage in `_`.
    fr, frh = stored == "dyn", stored == "dyn" or holder in ("buf", "box")
    # The store.
    if store == "bi":
        put = f"let v = {h.empty()}; {h.store('v', 'b')};"
    elif store == "put":
        it, call = fn("put", f"p: &mut {ht}, x: {t}", f"{h.store('(*p)', 'x')}; ()", free=fr)
        items += it
        put = f"let v = {h.empty()}; {call}(&mut v, b);"
    elif store == "put2":
        it, call = fn("put2", f"pp: &mut &mut {ht}, x: {t}", f"{h.store('(**pp)', 'x')}; ()", free=fr)
        items += it
        put = f"let v = {h.empty()}; let q = &mut v; {call}(&mut q, b);"
    elif store == "clause":
        body = f"{h.store('(*p)', 'x')}; ()"
        cs = caps(body, ["al"] if fr else ())
        items += (f"effect St {{ tail op put(p: &mut {ht}, x: {t}) -> Unit; }}\n"
                  f"handler StH{decl(cs)} for St {{ tail put(p: &mut {ht}, x: {t}) {{ {body} }} }}\n")
        put = f"let v = {h.empty()}; with s = StH{args(cs)} {{ s.put(&mut v, b) }};"
    elif store == "clo":
        put = f"let v = {h.empty()}; let f = |x: {t}| -> Unit {{ {h.store('v', 'x')}; () }}; f(b);"
    elif store == "ret":
        body = f"let v = {h.empty()}; {h.store('v', 'x')}; v"
        cs = caps(body, ["al"] if fr else ())
        items += f"fn mk{decl(cs)}(x: {t}) -> {ht} {{ {body} }}\n"
        put = f"let v = mk{args(cs)}(b);"
    elif store == "repl":
        put = (f"let v = {h.empty()}; let w = {h.empty()}; {h.store('w', 'b')}; "
               f"let w0 = replace(&mut v, w); destroy w0;")
    else:
        raise ValueError(store)
    hp_item, hp = fn("hp", f"y: &mut {ht}", takes("(*y)"), free=fr)
    # The use.
    end = f"destroy v; {after}"
    if use == "fmut":
        it, call = fn("app", f"p: &mut {ht}", takes("(*p)"), B, fr)
        items += it
        u = f"{call}(&mut v); {end}"
    elif use == "fmut2":
        it, call = fn("app", f"pp: &mut &mut {ht}", takes("(**pp)"), B, fr)
        items += it
        u = f"let q2 = &mut v; {call}(&mut q2); {end}"
    elif use == "fst":
        # A struct's field names `heap` for `_` (W-Name), so `app` takes the value out at that
        # type, and a `dyn` box it destroys is freed in `heap`.
        items += f"struct Hd: forget {{ p: &mut {heap(ht)} }}\n"
        hh = Holder(holder, heap(t), drop)
        it, call = fn("app", "hd: Hd", f"match {hh.take('(*hd.p)')} {{ Some(e) => {{ {run} }}, None => () }}", B,
                      "heap" if fr else False)
        items += it
        u = f"{call}(Hd {{ p: &mut v }}); {end}"
    elif use == "fhelp":
        it, call = fn("app", f"p: &mut {ht}", f"{hp}(p)", B)
        items += hp_item + it
        u = f"{call}(&mut v); {end}"
    elif use == "fval":
        it, call = fn("app", f"x: {ht}", "destroy x", B, frh)
        items += it
        u = f"{call}(v); {after}"
    elif use == "fref":
        it, call = fn("app", f"p: &{ht}", "()", B)
        items += it
        u = f"{call}(&v); {end}"
    elif use == "wdestroy":
        u = f"within {B} {{ destroy v }}; {after}"
    elif use == "wtake":
        u = f"within {B} {{ {takes('v')} }}; {end}"
    elif use == "wpop":
        items += hp_item
        u = f"within {B} {{ {hp}(&mut v) }}; {end}"
    elif use == "whand":
        it, call = fn("ex", f"p: &mut {ht}", f"within {B} {{ {hp}(p) }}")
        items += hp_item + it
        u = f"{call}(&mut v); {end}"
    elif use == "env":
        items += hp_item
        u = (f"let g: fn(&mut {ht}) -> Unit within {B} = |x: &mut {ht}| -> Unit {{ {hp}(x) }}; "
             f"g(&mut v); {end}")
    elif use == "lock":
        items += hp_item
        u = (f"let m = mutex<{ht}>(v); within {B} {{ lk.with_lock(&m, |x: &mut {ht}| -> Unit {{ {hp}(x) }}) }}; "
             f"destroy m; {after}")
    elif use == "lockfn":
        body = f"lk.with_lock(m, |x: &mut {ht}| -> Unit {{ {hp}(x) }})"
        it, call = fn("app", f"m: &Mutex[{ht}]", body, B)
        items += hp_item + it
        u = f"let m = mutex<{ht}>(v); {call}(&m); destroy m; {after}"
    elif use == "cl":
        it, call = fn("app", f"p: &mut {ht}", takes("(*p)"), B, fr)
        cs = caps(call)
        items += it + (f"effect K {{ tail op k(p: &mut {ht}) -> Unit; }}\n"
                       f"handler KH{decl(cs)} for K {{ tail k(p: &mut {ht}) {{ {call}(p) }} }}\n")
        u = f"with kk = KH{args(cs)} {{ kk.k(&mut v) }}; {end}"
    elif use == "rt":
        it, call = fn("app", f"x: {ht}", "destroy x", "realtime", frh)
        items += it
        u = f"{call}(v); {after}"
    else:
        raise ValueError(use)
    body = f"{make}\n        {put}\n        {u}\n        ()"
    if stored == "own":
        body = f"with bk = Bk[al] {{\n        {body}\n        }}"
    if re.search(r"\bl\b", body):
        body = f"with l = LgF {{\n        {body}\n    }}"
    mc = caps(body)
    extra = "".join(f", {e}" for e in ("St", "K") if f"effect {e} " in items)
    head = HEAD.format(act=act_c, a=act_s, extra=extra)
    return head + items + f"fn main{decl(mc)}() -> Unit {{\n    {body}\n}}\n"


STORES = ["bi", "put", "put2", "clause", "clo", "ret", "repl"]
HOLDERS = ["buf", "opt", "field", "box"]
USES = ["fmut", "fmut2", "fst", "fhelp", "fval", "fref", "wdestroy", "wtake", "wpop", "whand", "env",
        "lock", "lockfn", "cl", "rt"]
ACTS = ["ext", "quiet", "wide"]


def programs():
    progs = {}
    for s, x, h, u, a in itertools.product(STORES, STORED, HOLDERS, USES, ACTS):
        progs[f"{s}-{x}-{h}-{u}-{a}.w"] = program(s, x, h, u, a)
    return progs


def main():
    if len(sys.argv) != 3 or sys.argv[1] != "--emit":
        sys.exit("usage: routes.py --emit DIR")
    os.makedirs(sys.argv[2], exist_ok=True)
    for n, s in programs().items():
        with open(os.path.join(sys.argv[2], f"entry-carried-{n}"), "w") as fh:
            fh.write(s)


if __name__ == "__main__":
    main()
