#!/usr/bin/env python3
"""Route matrix of hole 7354 (mutant 127681 of R-frozen-state-reborrow-through-state-borrow):
two results of one handler instance whose loans reach the same storage, an `&mut` reborrowed
from an `&mut` the state holds and a shared borrow of the state (or through it), did not meet
in the caller.

Subject rules: R-Dyn R-HandOut R-Loan R-SharedState W-Type

usage: routes.py --emit DIR (writes `DIR/op-result-<row>.w`). `just matrices op-result` checks every
program and runs the monitors over the accepted ones (scripts/matrices.py, tests/matrices/list.txt);
the results history lives in spikes/r7100-loan/op-result/.

Program `<route>-<state>-<shared>-<writer>-<order>.w`:
  route   who performs: `main` the `with` body; `callee` a function given the capability
          (`fn f[h: Rd]()`); `closure` a closure capturing `h`; `dyn` a `dyn fn[h: Rd any]` box;
          `inst2a`/`inst2b`/`inst2c` two instances over the same `&mut x`, `g = S(h.get())`
          inside `h`: the writer's op on `g` and the shared one on `h` (a), the writer's on `h`
          and the shared one on `g` (b), both on `g` (c). `b` and `c` read through a borrow made
          through two instances' states, which the monitor does not see (core.md §8.23 [GAP],
          decision 7259's `two-inst-unseen.w`): their accepted rows are `unseen`, not `quiet`.
  state   what the state holds: `mut` `mut m: &mut Int`; `rc` `mut m: &Rc[heap] &mut Int`;
          `box` `mut m: Box[_] &mut Int` (freed in `finally`); `two` `mut m: P2 { a: &mut Int,
          b: &mut Int }`, the shared ops lending `a` (`x`) and the writers `b` (`y`): disjoint;
          `twosame` the same, every op on `a`; `three` `mut m: P3 { a: &mut Int, b: &mut Int,
          c: &mut Int }`, every op on `a` (decision 7383: three top loans, `result_sources`'s
          count; its rows' table is triage/table-three.txt); `own` `mut n: Int`; `shared`
          `mut m: &mut Int` under a `shared` receiver (R-SharedState).
  shared  the shared result `p`: `peek` `&self.m` (a borrow of the state, `&&mut Int`;
          `two`: `&self.m.a`); `peeko` the same in an `Option` (`-> Option<&&mut Int>`, read
          by a `match`: a value whose every borrow position is shared); `peeka` the same from an
          op taking a borrow argument (`peeka(&z)`, `-> &&mut Int`: the result's loan refines
          `&z`'s and reborrows the state's at once); `peekd` `&*self.m` (`-> &Int`, through
          the state's `&mut`); `peeks` the same declared `-> &{self} Int`; `again` `&*w1` of a
          second `get` result (one op performed twice).
  writer  `get` `w = h.get()`, `&mut *self.m`, written `*w = 5`; `pm` `q = h.pm()`,
          `&mut self.m`, written through it; `set` `h.set(5)`, the instance's own perform
          writing `*self.m`; `direct` `x = 5` in the caller (not under `callee`/`dyn`/`own`);
          `rd` `w = h.peekd()`, read only (the control: no write anywhere).
  order   letters in program order: `W` the writer's result taken, `P` the shared one taken,
          `X` the write (`rd`: a read), `U` the writer's result read, not written, `R` the
          shared result read. `set` and `direct` take no result: their orders lack `W`.
"""
import os, sys

ROUTES = ("main", "callee", "closure", "dyn", "inst2a", "inst2b", "inst2c")
STATES = ("mut", "rc", "box", "two", "twosame", "three", "own", "shared")
SHAREDS = ("peek", "peeko", "peeka", "peekd", "peeks", "again")
WRITERS = ("get", "pm", "set", "direct", "rd")
TAKE_ORDERS = ("WPXR", "WPRX", "WPX", "WPUR", "PWXR", "PWX", "PRWX", "WXPR")
NOTAKE_ORDERS = ("PXR", "PRX", "PX")


def state_parts(state):
    """(field decl, field type, deref of `self.m` to the Int the shared ops lend, the place
    the writers write, the place `pm` borrows, its type, the read of `peek`'s result `p` and
    the write through `pm`'s `q`, decls, setup, arg, teardown, handler caps, main caps)."""
    if state in ("mut", "shared"):
        return dict(field="mut m: &mut Int", ft="&mut Int", lend="*self.m", wr="*self.m",
                    pmp="self.m", pmt="&mut Int", peekp="self.m", peekt="&&mut Int",
                    rp="**p", wq="**q", decls="", setup="", arg="&mut x", tear="",
                    hcaps="", mcaps=[], fin="", direct="x")
    if state == "rc":
        return dict(field="mut m: Rc[heap] &mut Int", ft="Rc[heap] &mut Int", lend="**self.m",
                    wr="**self.m", pmp="self.m", pmt="Rc[heap] &mut Int", peekp="self.m",
                    peekt="&Rc[heap] &mut Int", rp="***p", wq="***q", decls="", setup="",
                    arg="rc[al](&mut x)", tear="", hcaps="[fr]", mcaps=["al: Alloc", "fr: Free"],
                    fin=" finally { let b = self.m; destroy[fr] b }", direct="x", hdecl="[fr: Free[heap]]")
    if state == "box":
        return dict(field="mut m: Box[_] &mut Int", ft="Box[_] &mut Int", lend="**self.m",
                    wr="**self.m", pmp="self.m", pmt="Box[_] &mut Int", peekp="self.m",
                    peekt="&Box[_] &mut Int", rp="***p", wq="***q", decls="", setup="",
                    arg="new[al] (&mut x)", tear="", hcaps="[fr]", mcaps=["al: Alloc", "fr: Free"],
                    fin=" finally { let b = self.m; destroy b }", direct="x")
    if state in ("two", "twosame"):
        w = "b" if state == "two" else "a"
        return dict(field="mut m: P2", ft="P2", lend="*self.m.a", wr=f"*self.m.{w}",
                    pmp=f"self.m.{w}", pmt="&mut Int", peekp="self.m.a", peekt="&&mut Int",
                    rp="**p", wq="**q", decls="struct P2: forget { a: &mut Int, b: &mut Int }\n",
                    setup="", arg="P2 { a: &mut x, b: &mut y }", tear="", hcaps="", mcaps=[],
                    fin="", direct="y" if state == "two" else "x")
    if state == "three":
        return dict(field="mut m: P3", ft="P3", lend="*self.m.a", wr="*self.m.a",
                    pmp="self.m.a", pmt="&mut Int", peekp="self.m.a", peekt="&&mut Int",
                    rp="**p", wq="**q",
                    decls="struct P3: forget { a: &mut Int, b: &mut Int, c: &mut Int }\n",
                    setup="let k = 4; ", arg="P3 { a: &mut x, b: &mut y, c: &mut k }", tear="",
                    hcaps="", mcaps=[], fin="", direct="x")
    if state == "own":
        return dict(field="mut n: Int", ft="Int", lend="self.n", wr="self.n", pmp="self.n",
                    pmt="Int", peekp="self.n", peekt="&Int", rp="*p", wq="*q", decls="",
                    setup="", arg="1", tear="", hcaps="", mcaps=[], fin="", direct=None)
    raise ValueError(state)


def ops(sp, used):
    """The effect's op declarations and the handler's clauses for the ops `used`."""
    decl = {
        "peek": f"tail op peek() -> {sp['peekt']};",
        "peeko": f"tail op peeko() -> Option<{sp['peekt']}>;",
        "peeka": f"tail op peeka(a: &Int) -> {sp['peekt']};",
        "peekd": "tail op peekd() -> &Int;",
        "peeks": "tail op peeks() -> &{self} Int;",
        "get": "tail op get() -> &mut Int;",
        "pm": f"tail op pm() -> &mut {sp['pmt']};",
        "set": "tail op set(v: Int) -> Unit;",
    }
    clause = {
        "peek": f"tail peek() {{ &{sp['peekp']} }}",
        "peeko": f"tail peeko() {{ Some<{sp['peekt']}>(&{sp['peekp']}) }}",
        "peeka": f"tail peeka(a: &Int) {{ &{sp['peekp']} }}",
        "peekd": f"tail peekd() {{ &{sp['lend']} }}",
        "peeks": f"tail peeks() {{ &{sp['lend']} }}",
        "get": f"tail get() {{ &mut {sp['wr']} }}",
        "pm": f"tail pm() {{ &mut {sp['pmp']} }}",
        "set": f"tail set(v: Int) {{ {sp['wr']} = v }}",
    }
    names = [o for o in decl if o in used]
    return " ".join(decl[o] for o in names), " ".join(clause[o] for o in names)


def body(sp, shared, writer, order, wi, pi):
    """The statements of `order` and the result, the writer's ops on instance `wi`, the shared
    ones on `pi`."""
    rshared = {"peek": sp["rp"], "peeka": sp["rp"],
               "peeko": f"match p {{ Some(q) => {sp['rp'].replace('p', 'q')}, None => 0 }}"}.get(shared, "*p")
    take_p = {"peek": f"let p = {pi}.peek();", "peekd": f"let p = {pi}.peekd();",
              "peeks": f"let p = {pi}.peeks();", "peeko": f"let p = {pi}.peeko();",
              "peeka": f"let p = {pi}.peeka(&z);",
              "again": f"let w1 = {pi}.get(); let p = &*w1;"}[shared]
    take_w = {"get": f"let w = {wi}.get();", "pm": f"let q = {wi}.pm();",
              "rd": f"let w = {wi}.peekd();"}.get(writer, "")
    x = {"get": "*w = 5;", "pm": f"{sp['wq']} = 5;", "set": f"{wi}.set(5);",
         "direct": f"{sp['direct']} = 5;", "rd": "let t = *w;"}[writer]
    u = {"get": "let u = *w;", "pm": f"let u = {sp['wq']};", "rd": "let u = *w;"}.get(writer, "")
    st = {"W": take_w, "P": take_p, "X": x, "U": u, "R": f"let v = {rshared};"}
    res = "v" if "R" in order else "0"
    return " ".join(st[c] for c in order) + f" {res}"


def program(route, state, shared, writer, order):
    if route.startswith("inst2") and (state != "mut" or writer in ("direct",)):
        return None
    if writer == "direct" and (route in ("callee", "dyn") or state == "own"):
        return None
    sp = state_parts(state)
    used = {shared if shared != "again" else "get"}
    used |= {"get": {"get"}, "pm": {"pm"}, "set": {"set"}, "direct": set(), "rd": {"peekd"}}[writer]
    if route.startswith("inst2"):
        used |= {"get"}
    edecl, clauses = ops(sp, used)
    recv = " shared" if state == "shared" else ""
    hcaps = sp.get("hdecl", "[fr: Free]") if sp["hcaps"] else ""
    pre = (sp["decls"] + f"effect Rd {{ {edecl} }}\n"
           + f"handler S{hcaps}({sp['field']}) for Rd{recv} {{ {clauses}{sp['fin']} }}\n")
    mcaps = list(sp["mcaps"])
    if route == "dyn" and "al: Alloc" not in mcaps:
        mcaps.append("al: Alloc")
    if route == "dyn" and "fr: Free" not in mcaps:
        mcaps.append("fr: Free")
    mc = f"[{', '.join(mcaps)}]" if mcaps else ""
    inst = f"S{sp['hcaps']}({sp['arg']})"
    head = f"fn main{mc}() -> Int {{ let x = 1; let y = 2; let z = 3; {sp['setup']}"
    tail = f"{sp['tear']}r }}\n"
    if route == "main":
        b = body(sp, shared, writer, order, "h", "h")
        return pre + head + f"let r = with h = {inst} {{ {b} }}; " + tail
    if route == "closure":
        b = body(sp, shared, writer, order, "h", "h")
        return pre + head + f"let r = with h = {inst} {{ let c = || -> Int {{ {b} }}; c() }}; " + tail
    if route == "callee":
        # `peeka(&z)` borrows a local of the callee's own (decision 8284: `main`'s `z` is not in
        # scope there, and every callee `peeka` row was W-Name).
        b = body(sp, shared, writer, order, "h", "h")
        return (pre + f"fn f[h: Rd]() -> Int {{ let z = 3; {b} }}\n" + head
                + f"let r = with h = {inst} {{ f[h]() }}; " + tail)
    if route == "dyn":
        b = body(sp, shared, writer, order, "h", "h")
        return (pre + head + f"let d = dyn[al] fn[h: Rd any] || -> Int {{ {b} }}; "
                + f"let r = with h = {inst} {{ d[h]() }}; destroy d; " + tail)
    wi, pi = {"inst2a": ("g", "h"), "inst2b": ("h", "g"), "inst2c": ("g", "g")}[route]
    b = body(sp, shared, writer, order, wi, pi)
    return pre + head + f"let r = with h = {inst} {{ with g = S(h.get()) {{ {b} }} }}; " + tail


def programs():
    out = {}
    for route in ROUTES:
        for state in STATES:
            for shared in SHAREDS:
                for writer in WRITERS:
                    orders = NOTAKE_ORDERS if writer in ("set", "direct") else TAKE_ORDERS
                    for order in orders:
                        s = program(route, state, shared, writer, order)
                        if s is not None:
                            out[f"{route}-{state}-{shared}-{writer}-{order}.w"] = s
    # decision 7259's probe (spikes/r7100-monitor-handles/triage/), copied beside this generator
    gap = os.path.join(os.path.dirname(os.path.abspath(__file__)), "two-inst-unseen.w")
    out["gap-two-inst-unseen.w"] = open(gap).read()
    return out


def main():
    if len(sys.argv) != 3 or sys.argv[1] != "--emit":
        sys.exit("usage: routes.py --emit DIR")
    os.makedirs(sys.argv[2], exist_ok=True)
    for n, s in programs().items():
        with open(os.path.join(sys.argv[2], f"op-result-{n}"), "w") as fh:
            fh.write(s)


if __name__ == "__main__":
    main()
