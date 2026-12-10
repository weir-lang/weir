#!/usr/bin/env python3
"""Route matrix of hole 7307 (finding 7306; docs/agent/rules.md 42): a requirement "a capability
of effect E serving region r is in the pool" met by a capability of another effect serving r. A
declared `drops {al}` naming an `Alloc` was held by a pool's `Free` serving its region, though the
destroyed value's glue may take the `Alloc` itself (`drop[a: Alloc[home]]`).

Subject rules: R-DropRow

usage: routes.py --emit DIR (writes `DIR/canon-alloc-<row>.w`). `just matrices canon-alloc` checks every program
and runs the monitors over the accepted ones (scripts/matrices.py, tests/matrices/list.txt); the results history
lives in spikes/r7100-canon/.

Every program has `f<T: drops {B}>` (B the capability the glue needs, `fb` below) called by `main`
at the instance `what`; `f` meets the requirement through `where`, handing `x: T` to code whose
pool is `supply`; `who` destroys it. Program name `what-supply-where-who`.
  what     the instance's glue: `aa` `drop[a: Alloc[home]]` allocating (a homed struct at the heap
           `al` serves); `ah` the same doing nothing; `an` `drop[a: Alloc]` (no region, the
           witness's `GA`); `ana` that allocating; `nest` a struct whose field is an `ah` (the
           field's glue); `fra` `drop[f: Free[home]]` under `f`'s `drops {al}` (sound: the glue
           frees only); `frf` the same under `drops {fr}`; `lg` `drop[l: Lg]` under `drops {l}`
           (a user effect: identity only).
  supply   the pool: `al` the `Alloc` itself; `fr` the `Free` serving its region only; `both` the
           two; `other` an arena's `Alloc` (another region); `hand` a handler `Bk[al]` of `Alloc`
           over `al`'s backing (its region, another instance); `handq` one over the arena's.
  where    `fn` a callee's `U: drops {…}` bound at a call; `glue` a struct's drop glue taking the
           pool as its capabilities, destroying its by-value `U` field; `handler` a handler's
           `U: drops {…}` at a `with`; `canon` a canonical declaration `canon<V> Ea<Wr<V>>` whose
           trait row is the pool's effects; `clo` a closure capturing the pool, calling the `fn`
           callee; `explicit` `destroy[pool] x` in `f` (the site path); `buf` and `deque` raw
           storage: `f` pushes `x` into a `Buf` (`Buf::push`, `drops {a}` on its `Alloc`) or a std
           `Deque` and hands the container to the `fn` callee (`Buf`'s glue destroys its
           elements with its `Free` alone).
  who      `self` the pool's holder destroys `x`; `fwd` it hands `x` to `k<U>`, a callee whose
           `drops` bound is that pool (`explicit`: `self` only).
"""
import itertools, os, re, sys

HEAD = """effect Lg { tail op lg(n: Int) -> Unit; }
handler LgF for Lg shared { tail lg(n: Int) { () } }
handler Bk[up: Alloc] for Alloc region up { tail alloc(l: Layout) { up.alloc(l) } tail free(m: Mem[_]) { up.free(m) } tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) } }
struct AA: destruct { c: Box[home] Int } drop[a: Alloc[home]] { let b = new[a] (1); destroy b }
struct AH: destruct { c: Box[home] Int } drop[a: Alloc[home]] { () }
struct AN: destruct { n: Int } drop[a: Alloc] { () }
struct ANA: destruct { n: Int } drop[a: Alloc] { let b = new[a] (1); destroy b }
struct NA: destruct { g: AH[home] }
struct FR: destruct { c: Box[home] Int } drop[f: Free[home]] { () }
struct LG: destruct { n: Int } drop[l: Lg] { l.lg(self.n) }
struct Wr<V>: destruct { u: V }
fn g<U>(x: U) -> Int { destroy x; 0 }
"""
# what: (type, value, `f`'s bound capability). Glue naming `home` is a homed struct's, at the
# heap `al` serves.
WHAT = {"aa": ("AA[heap]", "AA { c: new[al] (1) }", "al"),
        "ah": ("AH[heap]", "AH { c: new[al] (1) }", "al"),
        "an": ("AN", "AN { n: 1 }", "al"), "ana": ("ANA", "ANA { n: 1 }", "al"),
        "nest": ("NA[heap]", "NA { g: AH { c: new[al] (1) } }", "al"),
        "fra": ("FR[heap]", "FR { c: new[al] (1) }", "al"),
        "frf": ("FR[heap]", "FR { c: new[al] (1) }", "fr"), "lg": ("LG", "LG { n: 1 }", "l")}
# supply: [(parameter, its type in a signature, the argument `f` passes)]; `f` holds `al`, `fr`,
# `l` and, for `other`/`handq`, `aq: Alloc[q]` of its region parameter `q`.
SUPPLY = {"al": [("a", "Alloc", "al")], "fr": [("f", "Free", "fr")],
          "both": [("f", "Free", "fr"), ("a", "Alloc", "al")],
          "other": [("a", "Alloc[q]", "aq")], "hand": [("a", "Alloc", "bk")],
          "handq": [("a", "Alloc[q]", "bk")], "lg": [("l", "Lg", "l")]}
WHERE = ["fn", "glue", "handler", "canon", "clo", "explicit", "buf", "deque"]
USES = {"buf": "use std::buf::{Buf, Buf::with_capacity as c_new, Buf::push as c_push};\n",
        "deque": "use std::deque::{Deque, Deque::with_capacity as c_new, Deque::push_back as c_push};\n"}
WHO = ["self", "fwd"]


def program(what, supply, where, who):
    t, val, fb = WHAT[what]
    if (what == "lg") != (supply == "lg"):
        return None
    if where == "explicit" and who != "self":
        return None
    sup = SUPPLY[supply]
    regioned = supply in ("other", "handq")
    # A glue's capabilities and a canonical row's name no region but `home`: no route through
    # another region's `Alloc` by name (the handler over one serves its region by itself).
    if where in ("glue", "canon") and supply == "other":
        return None
    names = ", ".join(p for p, _, _ in sup)
    decls = ", ".join(f"{p}: {ty}" for p, ty, _ in sup)
    args = ", ".join(a for _, _, a in sup)
    rp = "<q: region>" if regioned and where in ("fn", "handler", "clo", "buf", "deque") else ""
    # `fwd`: the pool's holder hands `x` to `k`, whose own `drops` bound is that pool.
    kdecls = decls if rp else decls.replace("[q]", "")
    items = (f"fn k<W: drops {{{names}}}{', q: region' if rp else ''}>[{kdecls}](x: W) -> Int "
             "{ destroy x; 0 }\n") if who == "fwd" else ""
    kill = {"self": "destroy x; 0", "fwd": f"k<U>[{names}](x)"}[who]
    if where in ("fn", "clo", "buf", "deque"):
        tps = f"<U: drops {{{names}}}{', q: region' if rp else ''}>"
        items += f"fn h{tps}[{decls}](x: U) -> Int {{ {kill} }}\n"
        call = f"h<T>[{args}](x)"
        body = call if where == "fn" else f"let c = |y: T| -> Int {{ h<T>[{args}](y) }}; c(x)"
        if where in USES:
            ct = {"buf": "Buf", "deque": "Deque"}[where]
            body = (f"let v = c_new<T>[al](2usize); c_push<T>[al](&mut v, x); "
                    f"h<{ct}<T>>[{args}](v)")
    elif where == "glue":
        gk = {"self": "()", "fwd": f"let u = self.u; let z = k<U>[{names}](u); ()"}[who]
        items += f"struct H<U>: destruct {{ u: U }} drop[{decls.replace('[q]', '')}] {{ {gk} }}\n"
        body = f"let hh = H<T> {{ u: x }}; destroy[{args}] hh; 0"
    elif where == "handler":
        tps = f"<U: drops {{{names}}}{', q: region' if rp else ''}>"
        items += ("effect Eat<Self_> { tail op eat(x: Self_) -> Int; }\n"
                  f"handler HD{tps}[{decls}] for Eat<U> {{ tail eat(x: U) {{ {kill} }} }}\n")
        body = f"with c = HD<T>[{args}] {{ c.eat(x) }}"
    elif where == "canon":
        row = ", ".join(ty.replace("[q]", "") for _, ty, _ in sup)
        cdecls = decls.replace("[q]", "")
        items += (f"effect Ea<Self_> {{ tail op ea(x: Self_) -> Int row {{ {row} }}; }}\n"
                  f"handler HC<U>[{cdecls}] for Ea<U> {{ tail ea(x: U) {{ {kill} }} }}\n"
                  "canon<V> Ea<Wr<V>> = HC<Wr<V>>;\n")
        body = f"with c = canon Ea<Wr<T>>[{args}] {{ c.ea(Wr<T> {{ u: x }}) }}"
    else:  # explicit
        body = f"destroy[{args}] x; 0"
    if supply in ("hand", "handq"):
        up = "aq" if supply == "handq" else "al"
        body = f"with bk = Bk[{up}] {{ {body} }}"
    fcaps = [("al", "Alloc"), ("fr", "Free"), ("l", "Lg"), ("aq", "Alloc[q]")]
    used = [(n, ty) for n, ty in fcaps if n == fb or re.search(rf"\b{n}\b", body)]
    ftps = f"<T: drops {{{fb}}}{', q: region' if any(n == 'aq' for n, _ in used) else ''}>"
    fdecl = f"fn f{ftps}[{', '.join(f'{n}: {ty}' for n, ty in used)}](x: T) -> Int {{ {body} }}\n"
    margs = {"al": "al", "fr": "fr", "l": "l", "aq": "ar.alloc"}
    call = f"f<{t}>[{', '.join(margs[n] for n, _ in used)}]({val})"
    if any(n == "aq" for n, _ in used):
        call = f"let ar = arena[al](); let v = with ar {{ {call} }}; v"
    mcaps = [c for n, c in (("al", "al: Alloc"), ("fr", "fr: Free")) if re.search(rf"\b{n}\b", call)]
    return USES.get(where, "") + HEAD + items + fdecl + (
        f"fn main[{', '.join(mcaps)}]() -> Int {{\n    with l = LgF {{ {call} }}\n}}\n")


def programs():
    progs = {}
    for w, s, p, o in itertools.product(WHAT, SUPPLY, WHERE, WHO):
        src = program(w, s, p, o)
        if src is not None:
            progs[f"{w}-{s}-{p}-{o}.w"] = src
    return progs


def main():
    if len(sys.argv) != 3 or sys.argv[1] != "--emit":
        sys.exit("usage: routes.py --emit DIR")
    os.makedirs(sys.argv[2], exist_ok=True)
    for n, s in programs().items():
        with open(os.path.join(sys.argv[2], f"canon-alloc-{n}"), "w") as fh:
            fh.write(s)


if __name__ == "__main__":
    main()
