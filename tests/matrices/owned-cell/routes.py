#!/usr/bin/env python3
"""Route matrix of decision 7750 (design decision 83, W-Type clause 21): an owner held in
shared-reached storage (an `Rc`'s or `Ref`'s payload, past an `&`, a `shared` receiver's state)
replaced in place while a borrow into the storage it owns is live. The old owner's storage is
freed (or kept) and the borrow read after: the kernel accepted the in-place write, and the read
lands in freed storage (`violation[object-liveness]`). The rule refuses the built-in's write
operand, or the `&mut` handed on, wherever the written place's type owns storage.

Subject rules: R-Escape R-HandOut R-Loan R-ShapeStable R-SharedState R-Store W-ClosureBorrow W-Type

usage: routes.py --emit DIR (writes DIR/owned-cell-<row>.w); `just matrices owned-cell` checks
every program and runs the monitors over the accepted ones (scripts/matrices.py,
tests/matrices/list.txt). Derived from WriteHunt2's `c` generator and the OwnedCell prototype's
hunt programs h01, h25, h28, h30 (docs/research/owned-cell-kernel.md).

Program `<holder>-<kind>-<who>-<src>-<act>-<old>-<read>.w`:
  holder  where the payload `P { f: <kind>, w: Int }` lives: `rc1` an `Rc[heap] P`, written
          through it; `rc2` the same written through a second copy (`rc_clone`); `rcref` an
          `&Rc` (two shared borrows of one local `Rc`); `ref` a tracked arena's `Ref`
          (fields `Box[home]`, allocated by `a.alloc`); `st` a `shared` handler's state field
          `p: P`, the borrow taken and the write made in its clauses.
  kind    the field `f`: owning `box` `Box[heap] N`; `rc` an inner `Rc[heap] N`; `dyn` a `Box[heap]
          dyn fn() -> Int`; `arr` `Array[2] Box[heap] N`, element 0 written by `array_replace`;
          `opt` `Option<Box[heap] N>`; `bb` `Box[heap] Box[heap] N`, the inner box written;
          non-owning twins `int` `Int`, `inl` an inline struct `Q { k: Int }`.
  who     what writes: `dir` the place directly; `calh` a callee handed the holder's handle;
          `calf` a callee handed `&mut` of the written place; `clon` a closure called by name;
          `cloh` a closure handed on; `cb` a callback a clause calls; `cls` another clause (a
          handler holding the handle; for `st`, the `swap` clause the body performs).
  src     where the borrow into the owned storage comes from: `dir` a direct `&`; `cal` a
          callee's `&` result; `cls` a clause's `&` result (for `st`, the `peek` clause; the
          others write inside the `swap` clause).
  act     `rep` the owner replaced; `inp` an `Int` inside the owned storage written in place
          (`array_mut` for `arr`; none for `dyn` and `int`); `ro` only read (the twins a healthy
          share must keep).
  old     the replaced owner: `des` destroyed by the writer; `ret` returned to the unit holding
          the borrow and destroyed there before the read (not for `dir`, where it is `des`);
          `kept` destroyed after the read; `x` for `inp`/`ro`.
  read    `rd` the borrow read after the write; `nord` never read (quiet by construction).
Not written: `st` with `who` `cls` and a borrow in the clause itself (a clause performs on no
instance of its own), `st` `dir` with `src` `cls` (the `swap` clause's direct write is `cls`);
`ref` with a clause (`who` or `src` `cls`: a handler's state and an op's types name no arena
region) or a closure returning the old owner (a closure's `Box[_]` is `heap`).

Many rows are refused at every binary by other rules, as they should be: `dyn` (R-Store: the
box can hold a borrow), `opt` (R-ShapeStable), `calf` through a handle (W-Type clause 20),
`rcref` with a closure (R-Loan), `st` callees handed `&mut self.p` with a capability of the
state's, and `st` `arr` (`array_replace[pk]`, R-Loan).

At the kernel before decision 7750 (round r7600's `kernel-weir`, matrices cache bdd8ac9b9886)
5366 programs, 2837 accepted, 387 HOLE (all `rep` `des`/`ret` `rd` of `box`, `rc`, `arr`,
`bb`; object-liveness); at the rule (OwnedKernel's `tip-weir`, fe61595ef1bf) 1495 accepted,
no HOLE.
"""
import itertools, os, re, sys

HOLDERS = ("rc1", "rc2", "rcref", "ref", "st")
KINDS = ("box", "rc", "dyn", "arr", "opt", "bb", "int", "inl")
WHOS = ("dir", "calh", "calf", "clon", "cloh", "cb", "cls")
SRCS = ("dir", "cal", "cls")


# The field kinds. Templates over `@f` the field's place, `@q` the written place, `@w` the
# payload's `w`, `@a` the `Alloc` in scope, `@r` the region its values name, `@R` the region a
# type names, `@v` the old value, `@d` how its scope destroys a box: (struct kind, field type,
# initial value, written place, its type, the borrowed type, a borrow into the storage it owns,
# a read through borrow `@s`, a read of that storage in place, a write of it in place (None:
# none), the new value (`replace`, or `array_replace` of element 0 for `arr`), the old value's
# type, its teardown).
KIND = {
    "box": ("forget", "Box[@R] N", "new[@a] N { k: 1 }", "@f", "Box[@R] N", "Int",
            "&@q.k", "*@s", "@q.k", "@q.k = 5;",
            "new[@a] N { k: 2 }", "Box[@R] N", "@d @v;"),
    "rc": ("destruct", "Rc[@R] N", "rc[@a](N { k: 1 })", "@f", "Rc[@R] N", "Int",
           "&@q.k", "*@s", "@q.k", "@q.k = 5;",
           "rc[@a](N { k: 2 })", "Rc[@R] N", "@d @v;"),
    "dyn": ("forget", "Box[@R] dyn fn() -> Int", "dyn[@a] || -> Int { 1 }", "@f",
            "Box[@R] dyn fn() -> Int", "Box[@R] dyn fn() -> Int",
            "&@q", "@s()", "{ let d = &@q; d() }", None,
            "dyn[@a] || -> Int { 2 }", "Box[@R] dyn fn() -> Int", "@d @v;"),
    "arr": ("forget", "Array[2] Box[@R] N", "[new[@a] N { k: 1 }, new[@a] N { k: 3 }]", "@f",
            "Array[2] Box[@R] N", "Int",
            "{ let e = array_ref(&@q, 0usize); &(**e).k }", "*@s",
            "{ let e = array_ref(&@q, 0usize); (**e).k }",
            "let e = array_mut(&mut @q, 0usize); (**e).k = 5;",
            "new[@a] N { k: 2 }", "Box[@R] N", "@d @v;"),
    "opt": ("forget", "Option<Box[@R] N>", "Some<Box[@r] N>(new[@a] N { k: 1 })", "@f",
            "Option<Box[@R] N>", "Int",
            "match &@q { Some(b) => &(**b).k, None => &@w }", "*@s",
            "match &@q { Some(b) => (**b).k, None => 0 }",
            "match &mut @q { Some(b) => { (**b).k = 5 }, None => () };",
            "None<Box[@r] N>", "Option<Box[@R] N>",
            "match @v { Some(b) => { @d b }, None => () };"),
    "bb": ("forget", "Box[@R] Box[@R] N", "new[@a] (new[@a] N { k: 1 })", "(*@f)", "Box[@R] N", "Int",
           "&@f.k", "*@s", "@q.k", "@q.k = 5;",
           "new[@a] N { k: 2 }", "Box[@R] N", "@d @v;"),
    "int": ("forget", "Int", "1", "@f", "Int", "Int", "&@q", "*@s", "@q", None,
            "2", "Int", ""),
    "inl": ("forget", "Q", "Q { k: 1 }", "@f", "Q", "Int", "&@q.k", "*@s", "@q.k", "@q.k = 5;",
            "Q { k: 2 }", "Q", ""),
}


def sub(t, **kw):
    for key in sorted(kw, key=len, reverse=True):
        t = t.replace("@" + key, kw[key])
    return t


def caps(code, alloc, free):
    """The capability parameters code naming `al`, `fr` or `pk` in brackets needs (`alloc` and
    `free` the types of the first two)."""
    named = {n.strip() for b in re.findall(r"\[([a-z., ]*)\]", code) for n in b.split(",")}
    out = [f"{n}: {t}" for n, t in (("al", alloc), ("fr", free), ("pk", "Panic")) if n in named]
    return f"[{', '.join(out)}]" if out else ""


def args(capstr, alloc="al", free="fr"):
    """The capability arguments matching `caps`'s parameters, `alloc` for `al`, `free` for `fr`."""
    if not capstr:
        return ""
    names = {"al": alloc, "fr": free}
    return "[" + ", ".join(names.get(c.split(":")[0], c.split(":")[0])
                           for c in capstr[1:-1].split(", ")) + "]"


def program(holder, kind, who, src, act, old, read):
    (decl, ft, init, place, pt, bt, bor, deref, rd_in, inp, rep, ot, kill) = KIND[kind]
    if act == "inp" and inp is None:
        return None
    if act != "rep" and (old != "-" or read != "rd"):
        return None
    if act == "rep" and old == "-":
        return None
    if who == "dir" and old == "ret":
        return None  # the direct writer's unit is the borrow's: `ret` is `des`
    st, ref = holder == "st", holder == "ref"
    ret_old = act == "rep" and old != "des"
    if st and src == "cls" and who == "dir":
        return None  # the swap clause's direct write is `cls`
    if st and src != "cls" and who == "cls":
        return None  # a clause cannot perform on its own instance
    if ref and ("cls" in (who, src) or who in ("clon", "cloh", "cb") and ret_old):
        return None  # a handler's state, an op's or a closure's types name no arena region
    # Regions: the struct's fields (`home` in an arena cell), what main's values and types
    # name, what a callee's name.
    R = "home" if ref else "heap"
    mr, A = ("a", "a.alloc") if ref else ("heap", "al")
    cr = "r" if ref else "heap"
    gen = "<r: region>" if ref else ""
    calloc = f"Alloc[{cr}]"
    pty = "P[r]" if ref and kind not in ("int", "inl") else "P"
    items = ["struct N: forget { k: Int }", "struct Q: forget { k: Int }",
             f"struct P: {decl} {{ f: {sub(ft, R=R)}, w: Int }}"]

    def rt(reg):
        return sub(ot, R=reg) if ret_old else "Unit"

    def dest(reg):
        """How code over region `reg` destroys a box (an arena's frees nothing)."""
        return "destroy" if reg == "a" else "destroy[fr]"

    def act_on(q, a, reg, n=None):
        """The writing unit's body over written place `q` (the new value `n`, else one made
        through `a`), an expression of type `rt(reg)`."""
        if act == "rep":
            n = n or sub(rep, a=a, r=reg)
            e = (f"array_replace[pk](&mut {q}, 0usize, {n})" if kind == "arr"
                 else f"replace(&mut {q}, {n})")
            return f"{{ let old = {e}; {sub(kill, v='old', d=dest(reg))} }}" if old == "des" else e
        if act == "inp":
            return f"{{ {sub(inp, q=q)} }}"
        return f"{{ let t5 = {sub(rd_in, q=q)}; }}"

    def fld(pl):
        return sub(place, f=f"{pl}.f")

    # The holder: the payload place in the unit holding the borrow (`X`) and in the writer
    # (`Y`), the handle a `calh` callee or `cls` handler is handed, its type, the place over it.
    X, Y, harg, ht, hp = {
        "rc1": ("(*x)", "(*x)", "&x", "&Rc[heap] P", "(**h)"),
        "rc2": ("(*x)", "(*y)", "&y", "&Rc[heap] P", "(**h)"),
        "rcref": ("(**x)", "(**y)", "y", "&Rc[heap] P", "(**h)"),
        "ref": ("(*x)", "(*y)", "y", f"Ref[r] {pty}", "(*h)"),
        "st": ("self.p", "self.p", "&mut self.p", "&mut P", "(*h)"),
    }[holder]
    # The unit holding the borrow allocates through `ua` over region `ur` (main's, or the state
    # handler's `al`).
    ua, ur = ("al", "heap") if st else (A, mr)
    uf, ut = ("a.free", "_") if ref else ("fr", "heap")  # its `Free` for a callee, its types' region

    def writer(Yp):
        """The write: statements in the unit holding the borrow, binding `old` if it returns one."""
        bind = "let old = " if ret_old else ""
        # A callee is handed the new value, made by the unit holding the borrow.
        nvp, nva = ((f", nv: {sub(ot, R=cr)}", f", {sub(rep, a=ua, r=ur)}") if act == "rep"
                    else ("", ""))
        if who == "dir" or st and who == "cls":
            body = act_on(fld(Yp), ua, ur)
            return f"let old = {body};" if ret_old else f"{body};"
        if who == "calh":
            body = act_on(fld(hp), "al", cr, "nv")
            c = caps(body, calloc, f"Free[{cr}]")
            items.append(f"fn wr{gen}{c}(h: {ht}{nvp}) -> {rt(cr)} {{ {body} }}")
            return f"{bind}wr{args(c, ua, uf)}({harg}{nva});"
        if who == "calf":
            body = act_on("(*b)", "al", cr, "nv")
            c = caps(body, calloc, f"Free[{cr}]")
            items.append(f"fn sw{gen}{c}(b: &mut {sub(pt, R=cr)}{nvp}) -> {rt(cr)} {{ {body} }}")
            return f"{bind}sw{args(c, ua, uf)}(&mut {fld(Yp)}{nva});"
        t = rt(ut)
        clo = f"|| -> {t} {{ {act_on(fld(Yp), ua, ur)} }}"
        if who == "clon":
            return f"let g = {clo}; {bind}g();"
        if who == "cloh":
            items.append(f"fn run1(g: fn() -> {t}) -> {t} {{ g() }}")
            return f"{bind}run1({clo});"
        if who == "cb":
            items.append(f"effect Cb {{ tail op go(g: fn() -> {t}) -> {t}; }}")
            items.append(f"handler HC for Cb {{ tail go(g: fn() -> {t}) {{ g() }} }}")
            return f"{bind}with c = HC {{ c.go({clo}) }};"
        # `cls`: a handler holding the handle (for `st`, the `swap` clause: see below).
        body = act_on(fld("(**self.h)"), "al", "heap")
        c = caps(body, "Alloc[heap]", "Free[heap]")
        items.append(f"effect Wr {{ tail op w() -> {rt('heap')}; }}")
        items.append(f"handler HW{c}(mut h: &Rc[heap] P) for Wr {{ tail w() {{ {body} }} }}")
        return f"{bind}with c = HW{args(c)}({harg}) {{ c.w() }};"

    def getter(h):
        return sub(bor, q=fld(h), f=f"{h}.f", w=f"{h}.w")

    def borrow(Xp, rest):
        """The borrow `s` into the owned storage over payload place `Xp`, then `rest`."""
        b = sub(bt, R=cr)
        if src == "dir":
            return f"let s = {getter(Xp)}; {rest}"
        c = caps(getter("(*h)"), calloc, f"Free[{cr}]")
        if src == "cal":
            items.append(f"fn get{gen}{c}(h: &{pty}) -> &{b} {{ {getter('(*h)')} }}")
            return f"let s = get{args(c, ua, uf)}(&{Xp}); {rest}"
        items.append(f"effect Gt {{ tail op get(h: &P) -> &{sub(bt, R='heap')}; }}")
        items.append(f"handler HG{c} for Gt {{ tail get(h: &P) {{ {getter('(*h)')} }} }}")
        return f"with gt = HG{args(c)} {{ let s = gt.get(&{Xp}); {rest} }}"

    def tail(w):
        """The write `w`, the old owner's teardown, the read, as the block's value."""
        kl = sub(kill, v="old", d=dest(ur)) if ret_old else ""
        before, after = (kl, "") if old == "ret" else ("", kl)
        val = sub(deref, s="s") if read == "rd" else "0"
        return f"{w} {before} let r = {val}; {after} r"

    if st:
        pinit = f"P {{ f: {sub(init, a='al', r='heap')}, w: 0 }}"
        fin = "" if kind in ("int", "inl") else " finally { let q = self.p; destroy[fr] q; }"
        if src == "cls":
            # The borrow from `peek`; the write in `swap`, by `who` there.
            w = writer("self.p")
            sw_body = f"{w} old" if ret_old else f"{w} ()"
            hbody = (f"tail peek() {{ {getter('self.p')} }} tail swap() {{ {sw_body} }}{fin}")
            sc = caps(hbody, "Alloc[heap]", "Free[heap]")
            items.append(f"effect St {{ tail op peek() -> &{sub(bt, R='heap')}; "
                         f"tail op swap() -> {rt('heap')}; }}")
            items.append(f"handler HS{sc}(mut p: P) for St shared {{ {hbody} }}")
            bind = "let old = " if ret_old else ""
            m = f"with h = HS{args(sc)}({pinit}) {{ let s = h.peek(); {tail(bind + 'h.swap();')} }}"
        else:
            hbody = f"tail go() {{ {borrow('self.p', tail(writer('self.p')))} }}{fin}"
            sc = caps(hbody, "Alloc[heap]", "Free[heap]")
            items.append("effect St { tail op go() -> Int; }")
            items.append(f"handler HS{sc}(mut p: P) for St shared {{ {hbody} }}")
            m = f"with h = HS{args(sc)}({pinit}) {{ h.go() }}"
    else:
        blk = borrow(X, tail(writer(Y)))
        pinit = f"P {{ f: {sub(init, a=A, r=mr)}, w: 0 }}"
        if holder == "rc1":
            m = f"let x = rc[al]({pinit}); let v = {{ {blk} }}; destroy x; v"
        elif holder == "rc2":
            m = f"let x = rc[al]({pinit}); let y = rc_clone(&x); let v = {{ {blk} }}; destroy y; destroy x; v"
        elif holder == "rcref":
            m = f"let x0 = rc[al]({pinit}); let x = &x0; let y = &x0; let v = {{ {blk} }}; destroy x0; v"
        else:
            m = (f"let a = tracked_arena[al](); let v = with a {{ let x = alloc_ref(a, {pinit}); "
                 f"let y = x; {blk} }}; destroy a; v")
    decls = list(dict.fromkeys(items))
    return "\n".join(decls) + f"\nfn main{caps(m, 'Alloc', 'Free')}() -> Int {{ {m} }}\n"


def programs():
    progs = {}
    acts = [("rep", o, r) for o in ("des", "ret", "kept") for r in ("rd", "nord")]
    acts += [("inp", "-", "rd"), ("ro", "-", "rd")]
    for h, kd, w, s in itertools.product(HOLDERS, KINDS, WHOS, SRCS):
        for a, o, r in acts:
            p = program(h, kd, w, s, a, o, r)
            if p is not None:
                progs[f"{h}-{kd}-{w}-{s}-{a}-{o.replace('-', 'x')}-{r}.w"] = p
    return progs


def main():
    if len(sys.argv) != 3 or sys.argv[1] != "--emit":
        sys.exit("usage: routes.py --emit DIR")
    os.makedirs(sys.argv[2], exist_ok=True)
    for n, s in programs().items():
        with open(os.path.join(sys.argv[2], f"owned-cell-{n}"), "w") as fh:
            fh.write(s)


if __name__ == "__main__":
    main()
