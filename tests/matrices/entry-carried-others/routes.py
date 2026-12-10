#!/usr/bin/env python3
"""Hole 7279's other judgements: what a call stores through an `&mut` argument, read back out of
the holder, for checks other than the carriers': R-Escape (a stored borrow of a local read after
the local's scope), R-Loan (a stored borrow, then a write to its referent before the read),
region liveness (a stored arena reference read after the arena), R-Spawn (a stored borrow read
by a task while the executor's body, having yielded, writes its referent). Ten store routes each, and each
row's accepted neighbour `<judgement>c-<route>`, the holder read before what invalidates it
(decision 8282: until then no row was accepted, and the clause, `field` and `Buf`/`Box` rows were
refused by R-HandOut, R-Kinds and W-ExplicitDrop beside or before the judgement they are about).

Subject rules: R-Escape R-Loan R-Spawn

usage: routes.py --emit DIR (writes DIR/entry-carried-others-<row>.w, rows `judgement-route`); `just matrices
entry-carried-others` checks every program and runs the monitors over the accepted ones (scripts/matrices.py,
tests/matrices/list.txt). Results history: spikes/r7100-entry/carried/ (as others.py).
"""
import os, re, sys

HEAD = """use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::pop as buf_pop};
struct Q: forget copy { x: Int }
"""


def holder(kind, e):
    """(type, empty, store(place, x), take(place)) of a holder of `e`."""
    if kind == "buf":
        return (f"Buf<{e}>[_]", f"buf_with_capacity<{e}>[al](1usize)",
                lambda p, x: f"buf_push<{e}>[al](&mut {p}, {x})", lambda p: f"buf_pop<{e}>(&mut {p})")
    slot = {"opt": lambda p: p, "field": lambda p: f"{p}.o", "box": lambda p: f"*{p}"}[kind]
    ty = {"opt": f"Option<{e}>", "field": f"Ho<{e}>", "box": f"Box[_] Option<{e}>"}[kind]
    empty = {"opt": f"None<{e}>()", "field": f"Ho<{e}> {{ o: None<{e}>() }}",
             "box": f"new[al] None<{e}>()"}[kind]
    return (ty, empty,
            lambda p, x: f"match replace(&mut {slot(p)}, Some<{e}>({x})) {{ Some(o) => (), None => () }}",
            lambda p: f"replace(&mut {slot(p)}, None<{e}>())")


ROUTES = ["bi-buf", "bi-opt", "put-buf", "put-opt", "put2-opt", "clause-opt", "clo-opt", "field-opt",
          "box-opt", "ret-opt"]


def caps(text):
    return ([c for n, c in (("al", "al: Alloc"), ("th", "th: Threads"))
             if re.search(rf"\b{n}\b", text)])


# The task executor of the `spawn` judgement (decision 13272: was a `NurseryOn` child): its body
# runs beside its tasks once it has performed `yield_now()`.
TEXEC = """effect Tasks { once op yield_now() -> Unit; tail op spawn(f: held fn() -> Unit) -> Unit; }
handler TExec[th: Threads](s: Slots[Unit, once]) for Tasks shared strict cross {
    once yield_now() cont k { slot_push_ready(self.s, k) }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        par[th] i in 0..2 { loop { if slot_next(self.s) { let k = slot_take(self.s); resume k(()); slot_done(self.s) } else { break } } };
        slot_drop(self.s)
    }
}
"""


def decl(cs):
    return "[" + ", ".join(cs) + "]" if cs else ""


def args(cs):
    return "[" + ", ".join(c.split(":")[0] for c in cs) + "]" if cs else ""


def store(route, e, x, tps=""):
    """(items, statements making `v` and storing `x` into it, the take expression)."""
    who, kind = route.split("-")
    ty, empty, put, take = holder(kind, e)
    # `T: forget`, else `Option<T>` is `destruct` and R-Kinds refuses `Ho` before the route.
    items = "struct Ho<T: forget>: forget { o: Option<T> }\n" if kind == "field" else ""
    if who == "bi":
        return items, f"let v = {empty}; {put('v', x)};", take("v")
    if who == "put":
        body = f"{put('(*p)', 'x')}; ()"
        cs = caps(body)
        items += f"fn put{tps}{decl(cs)}(p: &mut {ty}, x: {e}) -> Unit {{ {body} }}\n"
        return items, f"let v = {empty}; put{args(cs)}(&mut v, {x});", take("v")
    if who == "put2":
        body = f"{put('(**pp)', 'x')}; ()"
        cs = caps(body)
        items += f"fn put2{tps}{decl(cs)}(pp: &mut &mut {ty}, x: {e}) -> Unit {{ {body} }}\n"
        return items, f"let v = {empty}; let q = &mut v; put2{args(cs)}(&mut q, {x});", take("v")
    if who == "clause":
        # The op declares `x` `keep` (R-HandOut clause 4): without it every clause row was R-HandOut's,
        # refused before the judgement it is about.
        body = f"{put('(*p)', 'x')}; ()"
        cs = caps(body)
        items += (f"effect St{tps} {{ tail op put(p: &mut {ty}, x: keep {e}) -> Unit; }}\n"
                  f"handler StH{tps}{decl(cs)} for St{tps.replace(': region', '')} {{ tail put(p: &mut {ty}, x: {e}) {{ {body} }} }}\n")
        return items, f"let v = {empty}; with s = StH{args(cs)} {{ s.put(&mut v, {x}) }};", take("v")
    if who == "clo":
        return items, f"let v = {empty}; let f = |x: {e}| -> Unit {{ {put('v', 'x')}; () }}; f({x});", take("v")
    if who == "field" or who == "box":
        raise ValueError(route)
    if who == "ret":
        items += f"fn mk{tps}(x: {e}) -> {ty} {{ Some<{e}>(x) }}\n"
        return items, f"let v = mk({x});", take("v")
    raise ValueError(route)


def program(judgement, route, ctl=False):
    """The row's program; `ctl` its accepted neighbour, the holder read before the invalidation
    (escape: inside the local's scope; loan: before the write; region: before `destroy a`; spawn:
    the parent writes nothing after the spawn)."""
    who, kind = route.split("-")
    if who in ("field", "box"):
        route = f"put-{who}"
    # A `Buf` or `Box` holder is destroyed once read (else W-ExplicitDrop beside the row's rule).
    drop = "destroy v; " if route.split("-")[1] in ("buf", "box") else ""
    if judgement == "escape":
        items, mk, take = store(route, "&Int", "&x")
        if route == "ret-opt":
            mk = "let v = None<&Int>(); v = mk(&x);"
        first, rest = mk.split(";", 1)
        read = f"match {take} {{ Some(r) => *r, None => 0 }}"
        # The neighbour makes the holder inside the local's scope too: one made outside holds the
        # borrow past the scope's end, R-Escape's verdict whether read after or not.
        body = (f"let k = {{ let x = 5; {first}; {rest.strip()} let k = {read}; {drop}k }}; k" if ctl else
                f"{first}; {{ let x = 5; {rest.strip()} () }}; let k = {read}; {drop}k")
    elif judgement == "loan":
        items, mk, take = store(route, "&Int", "&x")
        read = f"let k = match {take} {{ Some(r) => *r, None => 0 }};"
        body = f"let x = 5; {mk} {read} {drop}x = 6; k" if ctl else f"let x = 5; {mk} x = 6; {read} {drop}k"
    elif judgement == "region":
        items, mk, take = store(route, "Ref[q] Q", "y", "<q: region>")
        mk = mk.replace("Ref[q] Q", "Ref[a] Q")
        take = take.replace("Ref[q] Q", "Ref[a] Q")
        read = f"let k = match {take} {{ Some(r) => r.x, None => 0 }};"
        body = (f"let a = arena[al](); let y = alloc_ref(a, Q {{ x: 5 }}); {mk} "
                + (f"{read} {drop}destroy a; k" if ctl else f"destroy a; {read} {drop}k"))
    elif judgement == "spawn":
        items, mk, take = store(route, "&Int", "&x")
        items = TEXEC + items
        body = (f"let x = 5; {mk} let r = match {take} {{ Some(r) => r, None => &x }}; "
                f"with m = TExec[th](slots[al]()) {{ m.spawn(|| -> Unit {{ let z = *r; () }}); "
                f"{'()' if ctl else 'm.yield_now(); x = 9; ()'} }}; {drop}x")
    else:
        raise ValueError(judgement)
    return HEAD + items + f"fn main{decl(caps(body))}() -> Int {{\n    {body}\n}}\n"


def programs():
    """`judgement-route` rows, and `judgement`c-route`, each one's accepted neighbour. No `region`
    row of the `clause` route: an effect declares no region parameter (W-Type), so no op can be
    handed a holder of `Ref[q] Q`."""
    return {f"{j}{'c' if ctl else ''}-{r}.w": program(j, r, ctl)
            for j in ("escape", "loan", "region", "spawn") for ctl in (False, True) for r in ROUTES
            if (j, r) != ("region", "clause-opt")}


def main():
    if len(sys.argv) != 3 or sys.argv[1] != "--emit":
        sys.exit("usage: routes.py --emit DIR")
    os.makedirs(sys.argv[2], exist_ok=True)
    for n, s in programs().items():
        with open(os.path.join(sys.argv[2], f"entry-carried-others-{n}"), "w") as fh:
            fh.write(s)


if __name__ == "__main__":
    main()
