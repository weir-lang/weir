#!/usr/bin/env python3
"""Field routes of decision 7383 (mutation survivor `loans.rs:783:29`, `result_loan`'s guard
`behinds[0].is_empty()`): a call result refining one exclusive loan of a field holding an `&mut`
(`get(&mut t.a)`, `t.a: &mut Pt`) lends what that `&mut` points to as well, which its loan covers
whole: no field path of the argument's is a path into it.

Subject rules: R-Loan

usage: routes.py --emit DIR (writes `DIR/op-result-field-<row>.w`). `just matrices op-result-field` checks every
program and runs the monitors over the accepted ones (scripts/matrices.py, tests/matrices/list.txt);
the results history lives in spikes/r7100-loan/op-result/triage/.

Program `fld-<unit>-<result>-<obs>-<order>.w`, with P the field holding `&mut Pt` and E its
referent:
  unit    `param` `fn g(t: &mut T)` (P `(*t).a`); `byval` `fn g(t: T)` (P `t.a`); `local` in
          `main` (P `t.a`, the caller holding `&mut x` itself); `ref` `fn g(r: &mut &mut Pt)`
          (P `*r`: no field, the control).
  result  `get` `p = get(&mut P)` (`&mut (**r).b`), used by `*p = 5`; `peek` `p = peek(&mut P)`
          (`&(**r).b`), used by reading `*p`.
  obs     `shb` `w = &(*E).b` (the field `p` points to), read last; `sha` `w = &(*E).a`;
          `wb` `(*E).b = 5`; `wa` `(*E).a = 5`.
  order   `XU` the observation before `p`'s use, `UX` after.
"""
import os, sys

HEAD = """struct Pt: forget { a: Int, b: Int }
struct T: forget { a: &mut Pt, b: Int }
fn get(r: &mut &mut Pt) -> &mut Int { &mut (**r).b }
fn peek(r: &mut &mut Pt) -> &Int { &(**r).b }
"""
UNITS = {
    "param": ("(*t).a", "fn g(t: &mut T) -> Int {{ {b} }}\n", "g(&mut t)"),
    "byval": ("t.a", "fn g(t: T) -> Int {{ {b} }}\n", "g(t)"),
    "local": ("t.a", None, None),
    "ref": ("*r", "fn g(r: &mut &mut Pt) -> Int {{ {b} }}\n", "g(&mut t.a)"),
}


def program(unit, result, obs, order):
    place, fn, call = UNITS[unit]
    e = f"*{place}"
    use = "*p = 5;" if result == "get" else "let v = *p;"
    o = {"shb": f"let w = &({e}).b;", "sha": f"let w = &({e}).a;",
         "wb": f"({e}).b = 5;", "wa": f"({e}).a = 5;"}[obs]
    res = "*w" if obs.startswith("sh") else ("v" if result == "peek" else "0")
    steps = [o, use] if order == "XU" else [use, o]
    body = f"let p = {result}(&mut {place}); " + " ".join(steps) + f" {res}"
    setup = "let x = Pt { a: 1, b: 2 }; let t = T { a: &mut x, b: 3 };"
    if fn is None:
        return HEAD + f"fn main() -> Int {{ {setup} {body} }}\n"
    return HEAD + fn.format(b=body) + f"fn main() -> Int {{ {setup} {call} }}\n"


def programs():
    return {f"fld-{u}-{r}-{o}-{d}.w": program(u, r, o, d)
            for u in UNITS for r in ("get", "peek") for o in ("shb", "sha", "wb", "wa")
            for d in ("XU", "UX")}


def main():
    if len(sys.argv) != 3 or sys.argv[1] != "--emit":
        sys.exit("usage: routes.py --emit DIR")
    os.makedirs(sys.argv[2], exist_ok=True)
    for n, s in programs().items():
        with open(os.path.join(sys.argv[2], f"op-result-field-{n}"), "w") as fh:
            fh.write(s)


if __name__ == "__main__":
    main()
