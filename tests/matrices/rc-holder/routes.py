#!/usr/bin/env python3
"""Route matrix of decision 7820 (design decision 85, R-Loan clause 24): a shared borrow into an
`Rc` or `Arc` payload kept while the place holding the handle is written, the old handle's last
copy destroyed, and the borrow read after. Before decision 7820 no loan named the holder (storage
past a handle lends none), so the write ended nothing and the read landed in the freed cell
(`violation[object-liveness]`); the rule's holder loan is ended by every write of that place.

Subject rules: R-Escape R-Loan W-Type

usage: routes.py --emit DIR (writes DIR/rc-holder-<row>.w); `just matrices rc-holder` checks
every program and runs the monitors over the accepted ones (scripts/matrices.py,
tests/matrices/list.txt). Derived from the probes of docs/research/rc-loan-kernel.md
(`/var/tmp/r7600/RcLoan/hunt`, `p0`).

Program `<holder>-<kind>-<borrow>-<write>-<old>-<read>.w`:
  holder  the place holding the handle: `loc` a local; `fld` a struct field `x.h`; `box` a
          `Box` payload `*b`; `mut` the target `*m` of an `&mut` parameter; `st` an exclusive
          receiver's state field `self.h`, in a clause; `rcrc` an outer `Rc` local whose payload
          holds the handle, the borrow reaching through both.
  kind    `rc` an `Rc[heap] P`; `arc` an `Arc[heap] P`.
  borrow  how the borrow is taken and kept: `der` `&(*H).k`; `auto` `&H.k` (a field read's
          auto-dereference); `whole` `&*H`, read `(*s).k`; `gen` through `rd<T>(&T) -> &T`;
          `stc` stored in a struct `W { r: &(*H).k }`; `clo` captured by a closure called after.
  write   how the holder is written: `rep` `replace(&mut W, …)`; `asg` the old handle moved out
          and the place assigned; `cal` a callee handed `&mut W` that replaces it; `clo` a
          closure replacing it, called by name; `loop` replaced in one pass of a `loop`.
  old     the old handle: `des` destroyed before the read; `kept` destroyed after it (quiet:
          the old copy keeps the payload alive; a precision cost K5 shares with Rust).
  read    `rd` the borrow read after the write; `nord` not read after (quiet by construction).
Rows other rules refuse at every binary (a closure naming `self`) are kept: the matrix records
what each binary says. The `asg` write is not emitted for holders `fld`, `box`, `mut` and `st`:
Core W cannot move a handle out of a field, a box, an `&mut`'s target or handler state (W-Move,
and the assignment's implicit drop W-ExplicitDrop), so those rows tested nothing but that refusal
(e.g. `mut-rc-der-asg-des-nord`); `rep` is that write spelled the only way the language allows.
`auto` over a dereferenced holder (`*b`, `*m`, `*c`) is `&(*b).k`: `&*b.k` parsed as `&*(b.k)`,
refused as `Int cannot be dereferenced` (W-Type) whatever the write.
"""
import itertools, os, sys

HOLDERS = ("loc", "fld", "box", "mut", "st", "rcrc")
KINDS = ("rc", "arc")
BORROWS = ("der", "auto", "whole", "gen", "stc", "clo")
WRITES = ("rep", "asg", "cal", "clo", "loop")
OLDS = ("des", "kept")
READS = ("rd", "nord")


def program(holder, kind, borrow, write, old, read):
    ht = f"{'Rc' if kind == 'rc' else 'Arc'}[heap] P"
    new = lambda v: f"{kind}[al](P {{ k: {v} }})"
    decls = ["struct P: forget { k: Int }"]
    # B: the handle-typed place the borrow reaches through; W: the place written, of type WT,
    # whose fresh value is NW.
    B, W, WT, NW = {
        "loc": ("c", "c", ht, new(7)),
        "fld": ("x.h", "x.h", ht, new(7)),
        "box": ("*b", "*b", ht, new(7)),
        "mut": ("*m", "*m", ht, new(7)),
        "st": ("self.h", "self.h", ht, new(7)),
        "rcrc": ("*c", "c", f"Rc[heap] {ht}", f"rc[al]({new(7)})"),
    }[holder]
    if holder == "fld":
        decls.append(f"struct S: destruct {{ h: {ht}, g: Int }}")
    bor, rd = {
        "der": (f"let s = &(*{B}).k;", "*s"),
        "auto": (f"let s = &{f'({B})' if B.startswith('*') else B}.k;", "*s"),
        "whole": (f"let s = &*{B};", "(*s).k"),
        "gen": (f"let s = rd<Int>(&(*{B}).k);", "*s"),
        "stc": (f"let s = W {{ r: &(*{B}).k }};", "*s.r"),
        "clo": (f"let s0 = &(*{B}).k; let s = || -> Int {{ *s0 }};", "s()"),
    }[borrow]
    if borrow == "gen":
        decls.append("fn rd<T>(t: &T) -> &T { t }")
    if borrow == "stc":
        decls.append("struct W: forget { r: &Int }")
    wr = {
        "rep": f"let o = replace(&mut {W}, {NW});",
        "asg": f"let o = {W}; {W} = {NW};",
        "cal": f"let o = tk[al](&mut {W});",
        "clo": f"let k = || -> {WT} {{ replace(&mut {W}, {NW}) }}; let o = k();",
        "loop": (f"let o = {NW}; let i = 0; loop {{ if i >= 1 {{ break }} else "
                 f"{{ o = replace(&mut {W}, o); i = i +% 1 }} }};"),
    }[write]
    if write == "cal":
        decls.append(f"fn tk[al: Alloc[heap]](m: &mut {WT}) -> {WT} {{ replace(m, {NW}) }}")
    des = "destroy[al] o;"
    body = (f"{bor} {wr} {des if old == 'des' else ''} let v = {rd if read == 'rd' else '0'}; "
            f"{des if old == 'kept' else ''} v")
    if holder == "st":
        decls.append("effect E { tail op go() -> Int; }")
        decls.append(f"handler H[al: Alloc[heap]](mut h: {ht}) for E {{ tail go() {{ {body} }} "
                     f"finally {{ let x = self.h; destroy[al] x }} }}")
        main = f"with e = H[al]({new(1)}) {{ e.go() }}"
    elif holder == "mut":
        decls.append(f"fn f[al: Alloc[heap]](m: &mut {ht}) -> Int {{ {body} }}")
        main = f"let c = {new(1)}; let v = f[al](&mut c); destroy[al] c; v"
    else:
        mk, end = {
            "loc": (f"let c = {new(1)};", "destroy[al] c;"),
            "fld": (f"let x = S {{ h: {new(1)}, g: 0 }};", "destroy[al] x;"),
            "box": (f"let b = new[al] ({new(1)});", "destroy[al] b;"),
            "rcrc": (f"let c = rc[al]({new(1)});", "destroy[al] c;"),
        }[holder]
        main = f"{mk} let r = {{ {body} }}; {end} r"
    return "\n".join(decls) + f"\nfn main[al: Alloc[heap]]() -> Int {{ {main} }}\n"


def programs():
    return {
        f"{'-'.join(row)}.w": program(*row)
        for row in itertools.product(HOLDERS, KINDS, BORROWS, WRITES, OLDS, READS)
        if not (row[3] == "asg" and row[0] in ("fld", "box", "mut", "st"))
    }


def main():
    if len(sys.argv) != 3 or sys.argv[1] != "--emit":
        sys.exit("usage: routes.py --emit DIR")
    os.makedirs(sys.argv[2], exist_ok=True)
    for n, s in programs().items():
        with open(os.path.join(sys.argv[2], f"rc-holder-{n}"), "w") as fh:
            fh.write(s)


if __name__ == "__main__":
    main()
