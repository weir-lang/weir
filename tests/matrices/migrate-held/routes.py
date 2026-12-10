#!/usr/bin/env python3
"""The migrate-held route matrix (round r8100, docs/research/migrate-held-kernel.md): every way an
owner backed by an exclusive allocator instance is held by code whose task may move to another
thread before the owner is used or released, on both sides of R-Migrate.

One program per (holder, owner, depth, migration, clause use, clause kind, backing), named
`{holder}-{owner}-{depth}-{mig}-{use}-{kind}-{backing}`:

- holder: `st` a handler's state (`with k = K(o)`, released at the `with`'s exit), `stf` the same
  with a `finally` that does not read it, `sst` a `shared` handler's state, `sstr` a state field
  holding a struct that holds the owner, `ref` a state field borrowing the owner, which a local
  holds, `loc` a local, `stc` a local struct;
- owner: `arena` (released where it is dropped), `pool` (`destruct`: a local holding one destroys
  it by name, and a handler whose state holds one destroys it in its `finally`, W-ExplicitDrop).
  A `Box` is not drawn: destroying one needs a `Free` capability serving its region where it is
  destroyed (R-DropRow), which a handler's `finally` or a callee handed the box does not have;
- depth: `mk` the unit installs the backing and makes the owner, `cap` it makes the owner over a
  capability parameter, `p1` it is handed the owner by value, `p2` two calls down;
- mig: how the unit's task moves: `ws` a callee installs `WorkStealing` and suspends, `cl` the
  holder's own clause does (a stateless `M`'s for `loc`, `stc`), `mg` a capability parameter's
  clause `migrate()`s; and inside the holder's own `finally`, which the `with`'s exit runs
  before it releases the state (decision 8290): `fws` a callee installing `WorkStealing`, `fmg`
  a capability parameter's `migrate()`. A pending child's start (`ch`, and `fch` in a clause
  the `finally` performs) is retired with deferral (decision 13272);
- use: what `K`'s clause does with the owner: `pre` allocates in it before the clause's
  migration (the fixed set's finding, mutant 57992), `post` after it, `none` nothing;
- kind: `K`'s clause `tail` or `once`;
- backing: `ex` an exclusive stateful allocator (its token is affine), `sh` a `shared` one.

Subject rules: R-Migrate

usage: routes.py --emit DIR (writes `DIR/migrate-held-<row>.w`); `just matrices migrate-held` checks
every program and runs the monitors over the accepted ones (scripts/matrices.py,
tests/matrices/list.txt).
"""
import itertools
import os
import sys

BACKS = {
    "ex": (
        "Ex[al](0)",
        "handler Ex[up: Alloc](mut n: Int) for Alloc region up {\n    tail alloc(l: Layout) { self.n = self.n +% 1; up.alloc(l) }\n    tail free(p: Mem[_]) { up.free(p) }\n    tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) }\n}\n",
    ),
    "sh": (
        "Sh[al]",
        "handler Sh[up: Alloc] for Alloc shared region up {\n    tail alloc(l: Layout) { up.alloc(l) }\n    tail free(p: Mem[_]) { up.free(p) }\n    tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) }\n}\n",
    ),
}

# The owner's type, how it is made over backing `{b}`, and an allocation in owner place `{o}`
# (None: the owner allocates where it is made).
OWNERS = {
    "arena": ("Arena", "arena[{b}]()", "let q = alloc_ref({o}, P {{ x: 1 }});"),
    "pool": ("Pool", "pool[{b}]()", "let g = gen_new({o}, P {{ x: 1 }});"),
}
# Owners that are `destruct` (R-Kinds): a local holding one is destroyed by name, a handler's
# state holding one by its `finally`.
DESTRUCT = ("pool",)

HOLDERS = ["st", "stf", "sst", "sstr", "ref", "loc", "stc"]
STATE = ("st", "stf", "sst", "sstr", "ref")
DEPTHS = ["mk", "cap", "p1", "p2"]
MIGS = ["ws", "cl", "mg", "fws", "fmg", "gab", "nf", "anf", "aof"]
# The moves inside the holder's own `finally`, which runs at the `with`'s exit before the state
# is released: the statement, and the capability parameter `K` takes for it (`aof`: on an abort
# path leaving the `with`).
FIN_MOVES = {
    "fws": ("wait()", ""),
    "fmg": ("h.step()", "h: Hop"),
    "aof": ("wait()", ""),
}
# The other code that runs between the body and the state's release (decision 8290), each the
# holder's body: a guard on an abort path leaving the `with` (`gab`), a nested `with` whose
# `finally` moves (`nf`), an abort crossing it (`anf`), an abort crossing the holder's own
# moving `finally` (`aof`). The aborting ones run under `with f = Fl` around the holder.
EXIT_BODIES = {
    "gab": "let x = f.fail() on_abort { wait() }; x",
    "nf": "with j = J { 1 }",
    "anf": "with j = J { f.fail() }",
    "aof": "f.fail()",
}
ABORTS = ("gab", "anf", "aof")


def brackets(xs):
    return f"[{xs}]" if xs else ""


def program(holder, owner, depth, mig, use, kind, back):
    ty, make, touch = OWNERS[owner]
    ctor, back_decl = BACKS[back]
    items = [
        "struct P: forget copy { x: Int }\n",
        f"struct D: {'destruct' if owner in DESTRUCT else 'forget'} {{ a: {ty} }}\n",
        "fn wait() -> Unit { with io = WorkStealing { io.readable() } }\n",
        back_decl,
    ]
    once = kind == "once"
    items.append(f"effect E {{ {'once' if once else 'tail'} op e() -> Unit; }}\n")
    # What the holder's clause does with the owner, around its own migration under `cl`.
    place = {"st": "self.o", "stf": "self.o", "sst": "self.o", "sstr": "self.d.a"}.get(holder)
    used = touch.format(o=place) if (place and touch and use != "none") else ""
    moves = "wait();" if mig == "cl" else ""
    stmts = f"{used} {moves}" if use == "pre" else f"{moves} {used}"
    stmts = " ".join(stmts.split())
    if once:
        clause = f"once e() cont c {{ {stmts} resume c(()) }}".replace("  ", " ")
    else:
        clause = f"tail e() {{ {stmts} () }}".replace("  ", " ")
    if holder in STATE:
        field = {"sstr": "d: D", "ref": f"r: &{ty}"}.get(holder, f"o: {ty}")
        shared = " shared" if holder == "sst" else ""
        fin = ""
        kcaps = ""
        if mig in FIN_MOVES:
            stmt, kcaps = FIN_MOVES[mig]
            fin = f" finally {{ {stmt} }}"
        elif owner in DESTRUCT and holder != "ref":
            fin = f" finally {{ let x = self.{field[0]}; destroy x }}"
        elif holder == "stf":
            fin = " finally { () }"
        items.append(f"handler K{brackets(kcaps)}({field}) for E{shared} {{ {clause}{fin} }}\n")
    else:
        items.append(f"handler M for E {{ {clause} }}\n")
    if mig in ("mg", "fmg"):
        # `linear`: a `once` op may abort past a `destruct` local, an R-Bound the rows are not about.
        items.append("effect Hop { linear op step() -> Unit; }\n")
        items.append("handler HopH for Hop shared strict { linear step() cont k { migrate(); resume k(()) } }\n")
    if mig in ABORTS:
        items.append("effect F { raise op fail() -> Int; }\nhandler Fl for F { raise fail() { 0 } }\n")
    if mig in ("nf", "anf"):
        items.append("effect EJ { tail op j() -> Unit; }\nhandler J for EJ { tail j() { () } finally { wait() } }\n")
    # The body of the holder, run while it holds the owner.
    perform = "k.e();" if holder in STATE else ""
    if mig == "ws":
        body = f"{perform} wait(); 1"
    elif mig == "cl":
        body = "k.e(); 1" if holder in STATE else "with k = M { k.e(); 1 }"
    elif mig == "mg":
        body = f"{perform} h.step(); 1"
    elif mig in EXIT_BODIES:
        body = f"{perform} {EXIT_BODIES[mig]}"
    else:
        body = f"{perform} 1"
    body = " ".join(body.split())
    kargs = brackets(FIN_MOVES[mig][1].split(":")[0]) if mig in FIN_MOVES else ""
    if holder in ("st", "stf", "sst"):
        hold = f"with k = K{kargs}(o) {{ {body} }}"
    elif holder == "sstr":
        hold = f"with k = K{kargs}(D {{ a: o }}) {{ {body} }}"
    else:
        # A local holder of a `destruct` owner destroys it after the body.
        held = {"ref": "o", "loc": "hd", "stc": "s"}[holder]
        end = f"destroy {held}; " if owner in DESTRUCT else ""
        make_holder = {"ref": "", "loc": "let hd = o; ", "stc": "let s = D { a: o }; "}[holder]
        inner = f"with k = K{kargs}(&o) {{ {body} }}" if holder == "ref" else f"{{ {body} }}"
        hold = f"{make_holder}let w = {inner}; {end}w"
    if mig in ABORTS:
        hold = f"with f = Fl {{ {hold} }}"
    # `al` only where the unit uses it: the backing it installs.
    uses_al = depth == "mk"
    mcap = {"mg": "h", "fmg": "h"}.get(mig)
    mty = {"h": "Hop"}.get(mcap)
    caps = ", ".join((["al: Alloc"] if uses_al else []) + ([f"{mcap}: {mty}"] if mcap else []))
    args = ", ".join((["al"] if uses_al else []) + ([mcap] if mcap else []))
    made = lambda b: f"let o = {make.format(b=b)}; " + (touch.format(o="o") if touch else "")
    if depth == "mk":
        items.append(f"fn u{brackets(caps)}() -> Int {{ with b = {ctor} {{ {made('b')} {hold} }} }}\n")
        call = f"u{brackets(args)}()"
    elif depth == "cap":
        items.append(f"fn u[{', '.join(filter(None, [caps, 'c: Alloc']))}]() -> Int {{ {made('c')} {hold} }}\n")
        call = f"with b = {ctor} {{ u[{', '.join(filter(None, [args, 'b']))}]() }}"
    else:
        items.append(f"fn u{brackets(caps)}(o: {ty}) -> Int {{ {hold} }}\n")
        callee = "u"
        if depth == "p2":
            items.append(f"fn u2{brackets(caps)}(o: {ty}) -> Int {{ u{brackets(args)}(o) }}\n")
            callee = "u2"
        call = f"with b = {ctor} {{ {made('b')} {callee}{brackets(args)}(o) }}"
    if mig in ("mg", "fmg"):
        call = f"with io = WorkStealing {{ with h = HopH {{ {call} }} }}"
    # The pending child's starts (`ch`, `fch`) are retired with deferral (decision 13272).
    items.append(f"fn main[al: Alloc]() -> Int {{\n    {call}\n}}\n")
    return "".join(items)


def programs():
    out = {}
    for holder, owner, depth, mig, use, kind, back in itertools.product(
        HOLDERS, OWNERS, DEPTHS, MIGS, ["pre", "post", "none"], ["tail", "once"], BACKS
    ):
        # The clause's use of the owner is drawn only where it holds one by a field it can name
        # as an owner (`self.d.a`, a field of a struct field, names no region: W-Name); `post`
        # (after the clause's own migration) only where the clause migrates.
        has_use = holder in ("st", "stf", "sst")
        if use != "none" and not has_use:
            continue
        if use == "post" and mig != "cl":
            continue
        # The clause's kind matters only where the clause itself migrates.
        if kind == "once" and mig != "cl":
            continue
        # A move in the holder's own `finally` or on its exit path: a handler holder with no
        # `finally` of its own, over an arena (a pool's `finally` destroys it).
        late = mig in FIN_MOVES or mig in EXIT_BODIES
        if late and (holder not in ("st", "sst", "sstr", "ref") or owner != "arena"):
            continue
        name = f"{holder}-{owner}-{depth}-{mig}-{use}-{kind}-{back}.w"
        out[name] = program(holder, owner, depth, mig, use, kind, back)
    return out


def main():
    if len(sys.argv) != 3 or sys.argv[1] != "--emit":
        sys.exit("usage: routes.py --emit DIR")
    os.makedirs(sys.argv[2], exist_ok=True)
    for row, text in programs().items():
        with open(os.path.join(sys.argv[2], f"migrate-held-{row}"), "w") as f:
            f.write(text)


if __name__ == "__main__":
    main()
