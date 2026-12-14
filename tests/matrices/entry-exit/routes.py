#!/usr/bin/env python3
"""The exit matrix of round r7100's EntryExit (docs/agent/rules.md rule 42): what a code unit
leaves in the storage it received, judged at its exit (`entry.rs` `leave_unit`).

Subject rules: R-Dyn R-Escape R-Loan R-Migrate R-Par R-Spawn R-Store W-ClosureBorrow W-Type

usage: routes.py --emit DIR (writes `DIR/entry-exit-<row>.w`). `just matrices entry-exit` checks every program
and runs the monitors over the accepted ones (scripts/matrices.py, tests/matrices/list.txt); the results history
lives in spikes/r7100-entry/exit/.

Dimensions (every valid combination is one program):
  unit   who receives the value: a function (`fn`), a closure literal handed to a callee (`cb`),
         a closure called by name (`byname`), a `dyn` literal called by its maker (`dyn`), an op
         clause of each kind (`tail`, `once`, `linear`, `fallible`, `raise`, `terminal`), a
         canonical clause (`canon`), a clause whose body runs in a `par` branch (`par`, in a
         `shared cross` handler), `finally` and drop glue (the value is a `self` field there),
         a clause given it as a `self` field (`clause-self`), a closure capturing a function's
         parameter handed to a callee (`cap-cb`; its `spawn_local` child, `cap-child`, is retired
         with same-thread children, decision 13272), and a `with_lock` callback given the payload
         of a mutex holding what an `&mut` shape points to (`lock`, the `&mut` shapes only)
  shape  what it receives: `&mut &Rc[heap] S2` (`mRc`), `& &Rc[heap] S2` (`sRc`),
         `&mut &mut Int` (`mm`), `&mut S2` (`mS`), a by-value holder `SR { h: &Rc[heap] S2 }`
         (`vRc`)
  body   writes through the deep `&mut` (`write`); stores a borrow of one received position
         into another (`store`: the storage itself, `*x = &mut **x`); stores a local's borrow
         (`local`); only reads (`read`); nothing (`nothing`)
  read   where the written storage is read after the unit's write may have run: the caller
         after the call, through a borrow it held across it (`caller`); the unit after the
         write, through a borrow taken before it (`unit`); nowhere (`none`)

Program name `unit--shape--body--read`."""
import itertools, os, sys

S2 = "struct S2: forget { r: &mut Int }"
SR = "struct SR: forget { h: &Rc[heap] S2 }"

RC_CALLER = ("let cb = &b;", "*(*cb).r")
# name: dict(decls, ty, setup (main's), arg, td (main's teardown), pre (a borrow over X the unit
#   reads after the write, `Y` in `uread`), write, read (over X), uread (over Y), store, local,
#   caller (borrow main holds across the call, its read))
SHAPES = {
    "mRc": dict(decls=[S2], ty="&mut &Rc[heap] S2",
                setup="let n = 0; let b = rc[al](S2 { r: &mut n }); let rb = &b;", arg="&mut rb",
                td="destroy b;", pre="&**X", write="*(**X).r = 5", read="*(**X).r",
                uread="*(*Y).r", store="*X = &**X", local=None, caller=("", "*(*rb).r")),
    "sRc": dict(decls=[S2], ty="& &Rc[heap] S2",
                setup="let n = 0; let b = rc[al](S2 { r: &mut n }); let rb = &b;", arg="&rb",
                td="destroy b;", pre="&**X", write="*(**X).r = 5", read="*(**X).r",
                uread="*(*Y).r", store=None, local=None, caller=RC_CALLER),
    "mm": dict(decls=[], ty="&mut &mut Int", setup="let n = 0; let m = &mut n;", arg="&mut m",
               td="", pre="&**X", write="**X = 5", read="**X", uread="*Y",
               store="*X = &mut **X", local="let k = 7; *X = &mut k", caller=("", "*m")),
    "mS": dict(decls=[S2], ty="&mut S2", setup="let n = 0; let s2 = S2 { r: &mut n };",
               arg="&mut s2", td="", pre="&*(*X).r", write="*(*X).r = 5", read="*(*X).r",
               uread="*Y", store="(*X).r = &mut *(*X).r", local="let k = 7; (*X).r = &mut k",
               caller=("", "*s2.r")),
    "vRc": dict(decls=[S2, SR], ty="SR", setup="let n = 0; let b = rc[al](S2 { r: &mut n });",
                arg="SR { h: &b }", td="destroy b;", pre="X.h", write="*(*X.h).r = 5",
                read="*(*X.h).r", uread="*(*Y).r", store=None, local=None, caller=RC_CALLER),
}

UNITS = ["fn", "cb", "byname", "dyn", "tail", "once", "linear", "fallible", "raise", "terminal",
         "canon", "par", "clause-self", "finally", "glue", "cap-cb", "lock"]
BODIES = ["write", "store", "local", "read", "nothing"]
READS = ["caller", "unit", "none"]


def body(sh, kind, read, x):
    """The unit's body over received value `x`: statements and an `Int` tail."""
    sub = lambda s: s.replace("X", x)  # noqa: E731
    if kind == "nothing":
        return "0"
    if kind == "read":
        return sub(sh["read"])
    stmt = {"write": sh["write"], "store": sh["store"], "local": sh["local"]}[kind]
    stmt = sub(stmt) + ";"
    if read == "unit":
        return f"let y = {sub(sh['pre'])}; {stmt} {sh['uread'].replace('Y', 'y')}"
    return f"{stmt} 0"


def program(unit, sn, sh, kind, read):
    ty = sh["ty"]
    b = body(sh, kind, read, "self.h" if unit in ("clause-self", "finally", "glue") else "x")
    # Every unit but a function and a clause needs `al` for what main makes; a `dyn` literal
    # for itself.
    caps = ["al: Alloc"] if "[al]" in sh["setup"] or unit == "dyn" else []
    caps += ["l: Lock"] if unit == "lock" else []
    m = f"[{', '.join(caps)}]" if caps else ""
    hold, after = (sh["caller"][0] + " ", f"let u = {sh['caller'][1]}; ") if read == "caller" \
        else ("", "")
    main = lambda call: (f"fn main{m}() -> Int {{ {sh['setup']} {hold}let v = {call}; "  # noqa: E731
                         f"{after}{sh['td']} v }}\n")
    pre = "\n".join(dict.fromkeys(sh["decls"])) + "\n"
    if unit == "fn":
        return pre + f"fn f(x: {ty}) -> Int {{ {b} }}\n" + main(f"f({sh['arg']})")
    if unit == "cb":
        return (pre + f"fn app(g: fn({ty}) -> Int, x: {ty}) -> Int {{ g(x) }}\n"
                + main(f"app(|x: {ty}| -> Int {{ {b} }}, {sh['arg']})"))
    if unit == "byname":
        return pre + main(f"{{ let g = |x: {ty}| -> Int {{ {b} }}; g({sh['arg']}) }}")
    if unit == "dyn":
        return pre + main(f"{{ let d = dyn[al] |x: {ty}| -> Int {{ {b} }}; "
                          f"let u = d({sh['arg']}); destroy[al] d; u }}")
    if unit in ("tail", "once", "linear", "fallible", "raise", "terminal", "canon", "par"):
        k = "tail" if unit in ("canon", "par") else unit
        eff, hdr = ("Poke<Self_>", "Poke<Int>") if unit == "canon" else ("Poke", "Poke")
        # A `par` clause's body runs in a branch; a terminal clause ends in an outer terminal op
        # (R-Conform), the process's abort.
        hc, hcn, hk, hm = {"par": ("[th: Threads]", "[th]", " shared cross", "th: Threads"),
                           "terminal": ("[pr: Process]", "[pr]", "", "pr: Process")}.get(unit, ("", "", "", None))
        bb = f"par[th] i in 0..1 {{ let z = {{ {b} }}; }}; 0" if unit == "par" else b
        if k in ("once", "linear"):
            cl = f"{k} poke(x: {ty}) cont kk {{ let q = {{ {bb} }}; resume kk(q) }}"
        elif k == "terminal":
            cl = f"{k} poke(x: {ty}) {{ let q = {{ {bb} }}; pr.abort() }}"
        elif k == "fallible":
            cl = f"{k} poke(x: {ty}) {{ let q = {{ {bb} }}; q }}"
        else:
            cl = f"{k} poke(x: {ty}) {{ {bb} }}"
        canon = f"canon Poke<Int> = HP;\n" if unit == "canon" else ""
        inst = "canon Poke<Int>" if unit == "canon" else f"HP{hcn}"
        ops = f"{k} op poke(x: {ty}) -> Int;"
        mm = list(dict.fromkeys(caps + ([hm] if hm else [])))
        mmain = (lambda call: main(call).replace(f"fn main{m}()", f"fn main[{', '.join(mm)}]()")) \
            if mm != caps else main
        return (pre + f"effect {eff} {{ {ops} }}\n"
                f"handler HP{hc} for {hdr}{hk} {{ {cl} }}\n{canon}"
                + mmain(f"with hc = {inst} {{ hc.poke({sh['arg']}) }}"))
    if unit in ("clause-self", "finally"):
        cl = ("tail poke() { 0 } finally { let z = { " + b + " }; let hh = self.h; }"
              if unit == "finally" else "tail poke() { " + b + " }")
        return (pre + "effect Poke { tail op poke() -> Int; }\n"
                f"handler HP(mut h: {ty}) for Poke {{ {cl} }}\n"
                + main(f"with hc = HP({sh['arg']}) {{ hc.poke() }}"))
    if unit == "glue":
        return (pre + f"struct G: destruct {{ h: {ty} }} drop {{ let z = {{ {b} }}; }}\n"
                + main(f"{{ let s = G {{ h: {sh['arg']} }}; destroy s; 0 }}"))
    if unit == "cap-cb":
        return (pre + "fn app0(g: fn() -> Int) -> Int { g() }\n"
                f"fn f(x: {ty}) -> Int {{ app0(|| -> Int {{ {b} }}) }}\n" + main(f"f({sh['arg']})"))
    if unit == "lock":
        if not ty.startswith("&mut "):
            return None
        val = sh['arg'][len('&mut '):]
        if read == "caller" and sn == "mS":
            # `mutex(s2)` moves the struct in, so the caller cannot hold a borrow of it across the
            # call (W-Move on `s2` after it): it reads the written storage through the mutex.
            again = f"l.with_lock(&mx, |x: {ty}| -> Int {{ {sh['read'].replace('X', 'x')} }})"
            return (pre + f"fn main{m}() -> Int {{ {sh['setup']} let mx = mutex({val}); "
                    f"let v = l.with_lock(&mx, |x: {ty}| -> Int {{ {b} }}); let u = {again}; "
                    f"{sh['td']} v }}\n")
        return pre + main(f"{{ let mx = mutex({val}); "
                          f"l.with_lock(&mx, |x: {ty}| -> Int {{ {b} }}) }}")
    raise ValueError(unit)


def programs():
    progs = {}
    for unit, (sn, sh), kind, read in itertools.product(UNITS, SHAPES.items(), BODIES, READS):
        if kind in ("store", "local") and not sh[kind]:
            continue
        # Only a write is read after: the other bodies' rows read nowhere.
        if kind in ("read", "nothing") and read != "none":
            continue
        name = f"{unit}--{sn}--{kind}--{read}"
        p = program(unit, sn, sh, kind, read)
        if p is None:
            continue
        progs[name + ".w"] = p
    return progs


def main():
    if len(sys.argv) != 3 or sys.argv[1] != "--emit":
        sys.exit("usage: routes.py --emit DIR")
    os.makedirs(sys.argv[2], exist_ok=True)
    for n, s in programs().items():
        with open(os.path.join(sys.argv[2], f"entry-exit-{n}"), "w") as fh:
            fh.write(s)


if __name__ == "__main__":
    main()
