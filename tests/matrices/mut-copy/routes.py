#!/usr/bin/env python3
"""Route matrix of decision 7940 (design decision 86, R-Loan clause 14): a copy of an `&mut` `R`
(made one of several ways) is observed through, `R` is written through the other copy, and the
observation is read after. Before decision 7940 a copy took no loan, so nothing the write ended
was held by the observation, and the read after it saw the write (`violation[frozen-referent]`)
or a freed box (`violation[object-liveness]`); a copy is the reborrow `&mut *R` now, which the
write ends.

Subject rules: R-Escape R-Loan R-Store

usage: routes.py --emit DIR (writes DIR/mut-copy-<row>.w); `just matrices mut-copy` checks
every program and runs the monitors over the accepted ones (scripts/matrices.py,
tests/matrices/list.txt). Derived from the hunt of docs/research/mut-copy-kernel.md
(spikes/r7820-mut-copy/hunt/).

Program `<src>-<copy>-<write>-<obs>-<read>.w`:
  src    where `R` is: `loc` a local `let r = &mut n`; `par` a function's `&mut` parameter;
         `st` an exclusive handler's state field `self.r`, in a clause; `pay` the payload binder
         of `match &mut x`.
  copy   how the copy `q` is made: `let` `let q = R`; `arg` a callee wrapping it in a struct it
         returns, `q = wrapm(R).m`; `fld` a struct literal's field; `sto` a store `h.m = R`;
         `ret` returned through `id<&mut T>`; `cst` a `copy` struct holding it, copied; `opt` an
         `Option` holding it, copied and matched; `arr` an array holding it, copied, read by
         `array_mut`; `cap` `let q = R` inside a closure capturing `R`, called by name; `ctor`
         (with `opr` only) the instance built on `R` itself.
  write  what writes through `R`: `dir` a write (an `Int`) or `replace` and destroy (a box);
         `cal` a callee handed `R`; `clo` a closure capturing `R`, called by name; `ins` the
         clause of an outer instance built on `R` before the copy, entered by `y.wait()`.
  obs    what observes through `q`: `shr` `&*q` (an `Int`); `own` `&**q` (a `Box`, freed by the
         write); `opr` the borrow `p` a `shared` instance built on `q` lends inward to the
         callback of `a.peek(|p: &Int| -> Int { … })`, whose body is the observation (the
         write too, under `rd`): a borrow of the state leaves no clause (R-HandOut clause 8).
  read   `rd` the observation read after the write; `nord` read before it (quiet by
         construction: the copy's last use comes before the write).
Rows other rules refuse at every binary (a closure naming `self`) are kept: the matrix records
what each binary says.
"""
import itertools, os, sys

SRCS = ("loc", "par", "st", "pay")
COPIES = ("let", "arg", "fld", "sto", "ret", "cst", "opt", "arr", "cap", "ctor")
WRITES = ("dir", "cal", "clo", "ins")
OBSS = ("shr", "own", "opr")
READS = ("rd", "nord")


def program(src, copy, write, obs, read):
    box = obs == "own"
    T = "Box[heap] Int" if box else "Int"
    R = "self.r" if src == "st" else "r"
    decls = []
    if obs == "opr":
        decls.append("effect Pk2 { tail op peek(f: fn(&Int) -> Int) -> Int; }")
        decls.append("handler HS(mut h: &mut Int) for Pk2 shared { "
                     "tail peek(f: fn(&Int) -> Int) { f(&*self.h) } }")
    # The copy `q` of `R`; the statements making it, and any cleanup after the read.
    pre, post = [], []
    if copy in ("arg", "fld", "sto"):
        decls.append(f"struct W: forget {{ m: &mut {T} }}")
    if copy == "let" or copy == "cap":
        pre.append(f"let q = {R};")
    elif copy == "arg":
        decls.append(f"fn wrapm(x: &mut {T}) -> W {{ W {{ m: x }} }}")
        pre.append(f"let h = wrapm({R}); let q = h.m;")
    elif copy == "fld":
        pre.append(f"let h = W {{ m: {R} }}; let q = h.m;")
    elif copy == "sto":
        pre.append(f"let z0 = {'new[al] (0)' if box else '0'}; let h = W {{ m: &mut z0 }}; "
                   f"h.m = {R}; let q = h.m;")
        if box:
            post.append("destroy[al] z0;")
    elif copy == "ret":
        decls.append("fn id<U>(x: U) -> U { x }")
        pre.append(f"let q = id<&mut {T}>({R});")
    elif copy == "cst":
        decls.append(f"struct C: forget copy {{ m: &mut {T} }}")
        pre.append(f"let h = C {{ m: {R} }}; let h2 = h; let q = h2.m;")
    elif copy == "opt":
        pre.append(f"let h = Some<&mut {T}>({R}); let h2 = h; "
                   "let q = match h2 { Some(m) => m, None => loop { () } };")
    elif copy == "arr":
        pre.append(f"let h = [{R}]; let h2 = h; let qq = array_mut(&mut h2, 0usize); "
                   "let q = *qq;")
    # The write through `R`.
    if write == "ins":
        decls.append("effect Y { linear op wait() -> Unit; }")
        if box:
            decls.append("handler HY[al: Alloc[heap]](mut q: &mut Box[heap] Int) for Y { linear "
                         "wait() cont k { let o = replace(self.q, new[al] (7)); destroy[al] o; "
                         "resume k(()) } }")
        else:
            decls.append("handler HY(mut q: &mut Int) for Y { linear wait() cont k { "
                         "*self.q = 5; resume k(()) } }")
        wr = "y.wait();"
    else:
        direct = (f"let o = replace({R}, new[al] (7)); destroy[al] o;" if box
                  else f"*{R} = 5;")
        if write == "dir":
            wr = direct
        elif write == "cal":
            if box:
                decls.append("fn set[al: Alloc[heap]](x: &mut Box[heap] Int) -> Unit { "
                             "let o = replace(x, new[al] (7)); destroy[al] o; }")
                wr = f"set[al]({R});"
            else:
                decls.append("fn set(x: &mut Int) -> Unit { *x = 5 }")
                wr = f"set({R});"
        else:
            wr = f"let k = || -> Unit {{ {direct} }}; k();"
    # The observation through `q` (through `R` itself for `ctor`), read after or before `wr`.
    if obs == "opr":
        on = R if copy == "ctor" else "q"
        if read == "rd":
            core = f"with a = HS({on}) {{ a.peek(|p: &Int| -> Int {{ {wr} let v = *p; v }}) }}"
        else:
            core = f"with a = HS({on}) {{ let v = a.peek(|p: &Int| -> Int {{ *p }}); {wr} v }}"
    else:
        rd = "*s"
        open_ = f"let s = &**q;" if box else "let s = &*q;"
        if read == "rd":
            core = f"{open_} {wr} let v = {rd}; v"
        else:
            core = f"{open_} let v = {rd}; {wr} v"
    body = " ".join(pre) + f" let w = {{ {core} }}; " + " ".join(post) + " w"
    if copy == "cap":
        body = f"let c = || -> Int {{ {body} }}; c()"
    if write == "ins":
        body = (f"with y = HY[al]({R}) {{ {body} }}" if box else f"with y = HY({R}) {{ {body} }}")
    # The source of `R`.
    if src == "loc":
        if box:
            main = (f"fn main[al: Alloc]() -> Int {{ let n = new[al] (1); let r = &mut n; "
                    f"let v = {{ {body} }}; destroy[al] n; v }}")
        else:
            main = f"fn main() -> Int {{ let n = 1; let r = &mut n; {body} }}"
    elif src == "par":
        if box:
            decls.append(f"fn f[al: Alloc[heap]](r: &mut Box[heap] Int) -> Int {{ {body} }}")
            main = ("fn main[al: Alloc]() -> Int { let n = new[al] (1); let v = f[al](&mut n); "
                    "destroy[al] n; v }")
        else:
            decls.append(f"fn f(r: &mut Int) -> Int {{ {body} }}")
            main = "fn main() -> Int { let n = 1; f(&mut n) }"
    elif src == "st":
        decls.append("effect Q { tail op run() -> Int; }")
        if box:
            decls.append(f"handler HQ[al: Alloc[heap]](mut r: &mut Box[heap] Int) for Q {{ "
                         f"tail run() {{ {body} }} }}")
            main = ("fn main[al: Alloc]() -> Int { let n = new[al] (1); "
                    "let v = with q0 = HQ[al](&mut n) { q0.run() }; destroy[al] n; v }")
        else:
            decls.append(f"handler HQ(mut r: &mut Int) for Q {{ tail run() {{ {body} }} }}")
            main = "fn main() -> Int { let n = 1; with q0 = HQ(&mut n) { q0.run() } }"
    else:
        if box:
            decls.append("enum E: destruct { V(Box[heap] Int), N }")
            main = (f"fn main[al: Alloc]() -> Int {{ let x = V(new[al] (1)); "
                    f"let v = match &mut x {{ V(r) => {{ {body} }}, N => 0 }}; destroy[al] x; v }}")
        else:
            decls.append("enum E: forget { V(Int), N }")
            main = f"fn main() -> Int {{ let x = V(1); match &mut x {{ V(r) => {{ {body} }}, N => 0 }} }}"
    return "\n".join(decls) + "\n" + main + "\n"


def rows():
    for src, copy, write, obs, read in itertools.product(SRCS, COPIES, WRITES, OBSS, READS):
        if copy == "ctor" and obs != "opr":
            continue
        yield src, copy, write, obs, read


def programs():
    return {f"{'-'.join(row)}.w": program(*row) for row in rows()}


def main():
    if len(sys.argv) != 3 or sys.argv[1] != "--emit":
        sys.exit("usage: routes.py --emit DIR")
    os.makedirs(sys.argv[2], exist_ok=True)
    for n, s in programs().items():
        with open(os.path.join(sys.argv[2], f"mut-copy-{n}"), "w") as fh:
            fh.write(s)


if __name__ == "__main__":
    main()
