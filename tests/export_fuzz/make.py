"""Makes a case from a seed: a Weir library of `export "C"` types and functions over them, and a C host
that calls them, which keeps a model of what each handle holds.

A case is plain data (`case`), so that `run.py` can keep it and take parts of it out: `weir` and `host`
write what is left of it. An operation on a slot that holds nothing does nothing, so any part may go.
"""

import random

LIB = "fuzzed"
KINDS = ("LIST", "ONE", "ATOMIC", "PAIR", "SORTS", "MOOD", "HOLDER")
OWN = 3
SHARED = OWN
# What C or C++ has for itself, or the header might: a host never sees it, the library's messages say it.
NAMES = ["t", "of", "unix", "long", "char", "class", "int", "bag", "v_len", "signed", "template", "size_t", "fuzzed_x"]
DOCS = ["Says /* what */ it does.", "Of `src/*.c`, and // more.", "A \\ at the end \\", 'Quotes "so" and ??/ so.', "Plain.", "*/", "é"]
SCALARS = {
    "i8": ("int8_t", 8, 1), "u8": ("uint8_t", 8, 0), "i16": ("int16_t", 16, 1), "u16": ("uint16_t", 16, 0),
    "i32": ("int32_t", 32, 1), "u32": ("uint32_t", 32, 0), "i64": ("int64_t", 64, 1), "u64": ("uint64_t", 64, 0),
    "usize": ("size_t", 64, 0), "f32": ("float", 32, 1), "f64": ("double", 64, 1), "Bool": ("bool", 1, 0),
}
NUMBERS = [s for s in SCALARS if s != "Bool"]


def number(r):
    edge = [0, 1, -1, 2**63 - 1, -(2**63), 2**31 - 1, -(2**31), 255, 256]
    return r.choice(edge) if r.random() < 0.2 else r.randint(-1000, 1000)


def literal(n):
    return "INT64_MIN" if n == -(2**63) else f"INT64_C({n})"


def array(vs):
    return "(const int64_t[]){" + ", ".join(map(literal, vs or [0])) + "}"


# --- the case ---


def case(seed):
    """The case of `seed`."""
    r = random.Random(seed)
    types = []
    for k in range(r.randint(2, 6)):
        kind = r.choice(KINDS)
        if k == 0 and kind == "HOLDER":
            kind = "LIST"
        t = {"name": f"{r.choice(['Bag', 'Jar', 'Log', 'Node'])}{k}", "kind": kind, "drop": False, "linear": False, "holds": None}
        if kind == "HOLDER":
            t["holds"] = r.randrange(k)
        if kind not in ("SORTS", "MOOD"):
            t["drop"] = r.random() < 0.5
            t["linear"] = not t["drop"] and kind == "PAIR" and r.random() < 0.5
        t["docs"] = r.sample(DOCS, r.randint(0, 2))
        types.append(t)
    # One that holds another that has to be taken apart is R-Linear's to judge, not this one's.
    for t in types:
        if t["holds"] is not None and types[t["holds"]]["linear"]:
            types[t["holds"]]["linear"] = False
    exports = []
    for k, t in enumerate(types):
        ops = ["len", "at", "sum", "copy", "more", "name", "add", "swap", "take", "risk", "over", "text", "call", "call"]
        ops += {"HOLDER": ["put", "pull", "open", "see"], "ATOMIC": ["hit", "hit"]}.get(t["kind"], [])
        few = r.sample(ops, r.randint(4, len(ops)))
        if t["kind"] == "HOLDER":
            few += ["put", "pull"]
        for op in ["new", "end"] + few:
            exports.append(export(r, len(exports), op, k))
    for _ in range(r.randint(0, 2)):
        exports.append(export(r, len(exports), "mix", None))
    r.shuffle(exports)
    c = {"seed": seed, "types": types, "exports": exports, "fast": r.random() < 0.6, "rounds": r.choice([1, 5, 40])}
    c["wrongs"] = 0
    c["before"] = [o for k in range(len(types)) for o in [new_op(r, c, k, SHARED)] if o] + script(r, c, r.randint(10, 40), 0, False)
    c["threads"] = [script(r, c, r.randint(10, 40), 0, True) for _ in range(r.choice([0, 2, 3, 4]))]
    c["after"] = script(r, c, r.randint(0, 20), 0, False)
    return c


def export(r, n, op, t):
    e = {"id": n, "op": op, "type": t, "names": r.sample(NAMES, 2), "link": r.random() < 0.3, "docs": r.sample(DOCS, r.randint(0, 2))}
    if op == "new":
        # How many numbers it answers `None` for.
        e["none"] = r.choice([None, None, 0, 1, 3])
    if op == "call":
        e["mode"] = r.choice("rwo")
    if op == "mix":
        e["takes"] = [(r.choice(["plain", "view", "mut", "array"]), r.choice(NUMBERS)) if r.random() < 0.4 else ("plain", r.choice(list(SCALARS))) for _ in range(r.randint(1, 12))]
    return e


def handles(e):
    """The handles `e` takes: whether each is read (`r`), changed (`w`) or ended (`o`), and its type, where
    `None` is the one that the export's own type holds."""
    t, op = e["type"], e["op"]
    if op in ("new", "mix"):
        return []
    if op in ("more",):
        return [("r", t), ("r", t)]
    if op == "swap":
        return [("w", t), ("w", t)]
    if op == "take":
        return [("w", t), ("o", t)]
    if op == "put":
        return [("w", t), ("o", None)]
    return [({"end": "o", "open": "o", "add": "w", "pull": "w"}.get(op, e.get("mode", "r")), t)]


def taken(c, e):
    return [(how, c["types"][e["type"]]["holds"] if t is None else t) for how, t in handles(e)]


def new_op(r, c, t, slot):
    es = [e for e in c["exports"] if e["op"] == "new" and e["type"] == t]
    return {"do": "call", "e": es[0]["id"], "s": [slot], "v": [number(r) for _ in range(r.randint(0, 6))]} if es else None


def script(r, c, n, depth, threaded, out_of=()):
    """`n` operations, inside calls that have a value of each of `out_of` in the way said there."""
    out = []
    types = range(len(c["types"]))
    while len(out) < n:
        p = r.random()
        if p < 0.3:
            op = new_op(r, c, r.choice(types), r.randrange(OWN))
        elif p < 0.4 and threaded and depth == 0:
            op = {"do": "give", "type": r.choice(types), "s": r.randrange(OWN)}
        elif p < (0.55 if depth else 0.42) and c["wrongs"] < 12:
            op = wrong(r, c, out_of)
        else:
            e = r.choice([e for e in c["exports"] if e["op"] not in ("over", "new")])
            hs = taken(c, e)
            op = {"do": "call", "e": e["id"], "v": [number(r) for _ in range(r.randint(1, 6))]}
            # Everyone reads the shared ones.
            op["s"] = [r.randrange(OWN + 1) if how == "r" else r.randrange(OWN) for how, _ in hs]
            if e["op"] == "call" and depth < 2 and r.random() < 0.7:
                op["inner"] = script(r, c, r.randint(1, 6), depth + 1, threaded, [*out_of, (e["type"], e["mode"])])
                op["spawn"] = r.random() < 0.3
        if op:
            out.append(op)
    return out


def wrong(r, c, out_of):
    """A call the library has to end the process at: its `n`th runs in the run that is given `n`."""
    takers = [e for e in c["exports"] if handles(e)]
    e = r.choice(takers)
    hs = taken(c, e)
    # What excludes the way that a call outside has its value in.
    clash = [(f, i) for f in takers for i, (way, k) in enumerate(taken(c, f)) for of, has in out_of if k == of and (has == "w" or has == "r" and way != "r")]
    if clash and r.random() < 0.7:
        e, at = r.choice(clash)
        hs, how = taken(c, e), "held"
    elif e["op"] == "over":
        how, at = "over", 0
    else:
        ways = ["null", "ended", "gone", "slot", "type", "foreign"]
        if len(hs) == 2 and hs[0][1] == hs[1][1] and {hs[0][0], hs[1][0]} != {"r"}:
            ways += ["twice"] * 3
        how, at = r.choice(ways), r.randrange(len(hs))
    c["wrongs"] += 1
    others = [k for k in range(len(c["types"])) if hs and k != hs[at][1]]
    return {"do": "wrong", "n": c["wrongs"], "e": e["id"], "at": at, "how": how, "bit": r.randrange(31), "other": r.choice(others) if others else 0}


# --- the library ---


def sym(c, e):
    name = own_name(c, e)
    return f"c_{name}" if e["link"] else name


def own_name(c, e):
    return f"{e['op']}_{e['id']}"


def heap(c, k):
    """Whether ending a value of type `k` frees memory."""
    t = c["types"][k]
    return t["kind"] in ("LIST", "ONE", "SORTS") or t["holds"] is not None and heap(c, t["holds"])


def numbers(c, k, of):
    """What binds `ns` to the numbers of `of`, a borrow of a value of type `k`."""
    return {
        "LIST": f"let ns = {of}.v.as_slice();",
        "ONE": f"let one = [*{of}.n]; let ns = one.as_slice();",
        "ATOMIC": f"let one = [{of}.n.load(SeqCst)]; let ns = one.as_slice();",
        "PAIR": f"let one = [i64::from({of}.a), i64::from({of}.b)]; let ns = one.as_slice();",
        "HOLDER": f"let one = [{of}.n]; let ns = one.as_slice();",
    }.get(c["types"][k]["kind"], f"let all = list{k}({of}); let ns = all.as_slice();")


def lists(c, k):
    return c["types"][k]["kind"] in ("SORTS", "MOOD")


def grows(c, k):
    return c["types"][k]["kind"] in ("LIST", "SORTS")


def docs(lines):
    return "".join(f"/// {l}\n" for l in lines)


def declared(c, k):
    t = c["types"][k]
    n, kind = t["name"], t["kind"]
    out = docs(t["docs"])
    if kind == "SORTS":
        out += f'pub export "C" enum {n} {{ Nil{k}, One{k}(i64), Many{k}(Buf<i64>) }}\n'
        out += f"fn list{k}(t: &{n}) -> Buf<i64> with Alloc {{ match t {{ Nil{k} => Buf::new(), One{k}(n) => Buf::from_slice(&[*n]), Many{k}(v) => Buf::from_slice(v.as_slice()) }} }}\n"
        new = f"match v.len() {{ 0 => Nil{k}, 1 => One{k}(v.get(0).copied() ?? 0), _ => Many{k}(Buf::from_slice(v)) }}"
        add = f"let all = list{k}(&*t); all.push(x); *t = if all.len() == 1 {{ One{k}(x) }} else {{ Many{k}(all) }}"
    elif kind == "MOOD":
        out += f'pub export "C" enum {n}: copy {{ Calm{k}, Loud{k}(i64) }}\n'
        out += f"fn list{k}(t: &{n}) -> Buf<i64> with Alloc {{ match t {{ Calm{k} => Buf::new(), Loud{k}(n) => Buf::from_slice(&[*n]) }} }}\n"
        new = f"match v.get(0) {{ Some(n) => Loud{k}(*n), None => Calm{k} }}"
        add = f"*t = match *t {{ Calm{k} => Loud{k}(x), Loud{k}(n) => Loud{k}(n +% x) }}"
    else:
        held = c["types"][t["holds"]]["name"] if t["holds"] is not None else ""
        fields = {"LIST": "v: Buf<i64>", "ONE": "n: Box<i64>", "ATOMIC": "n: Atomic<i64>", "PAIR": "a: i32, b: u8", "HOLDER": f"held: Option<{held}>, n: i64"}[kind]
        out += f'pub export "C" struct {n}{": linear" if t["linear"] else ""} {{ {fields} }}'
        if t["drop"]:
            out += f" drop {{\n    // SAFETY: an `Atomic`, only ever borrowed shared.\n    unsafe {{ ptr_ref(ENDS{k}) }}.fetch_add(1, SeqCst);\n}}"
        out += "\n"
        first = "v.get(0).copied() ?? 0"
        new = {
            "LIST": f"{n} {{ v: Buf::from_slice(v) }}",
            "ONE": f"{n} {{ n: Box::new({first}) }}",
            "ATOMIC": f"{n} {{ n: atomic({first}) }}",
            "PAIR": f"{n} {{ a: ({first}).wrap::<i32>(), b: (v.get(1).copied() ?? 0).wrap::<u8>() }}",
            "HOLDER": f"{n} {{ held: None, n: {first} }}",
        }[kind]
        add = {
            "LIST": "t.v.push(x)",
            "ONE": "*t.n +%= x",
            "ATOMIC": "let _ = t.n.fetch_add(x, SeqCst);",
            "PAIR": "t.a = (i64::from(t.a) +% x).wrap::<i32>()",
            "HOLDER": "t.n +%= x",
        }[kind]
    if t["drop"]:
        out += f'static ENDS{k}: Atomic<i64>;\npub export "C" fn ends{k}() -> i64 {{\n    // SAFETY: as in its `drop`.\n    unsafe {{ ptr_ref(ENDS{k}) }}.load(SeqCst)\n}}\n'
    row = " with Alloc" if kind in ("LIST", "ONE", "SORTS") else ""
    out += f"fn make{k}(v: &[i64]) -> {n}{row} {{ {new} }}\n"
    row = " with Alloc" if grows(c, k) else ""
    out += f"fn add{k}(t: &mut {n}, x: i64){row} {{ {add} }}\n"
    row = " with Alloc" if lists(c, k) else ""
    out += f"fn sum{k}(t: &{n}) -> i64{row} {{ {numbers(c, k, 't')} total(ns) }}\n"
    return out


def over(c, k, of):
    """What ends `of`, which has no other end: a `linear` value is taken apart."""
    return f"let {c['types'][k]['name']} {{ a: _, b: _ }} = {of};" if c["types"][k]["linear"] else ""


def body(c, e):
    """The signature after the name, the row and the body of `e`."""
    op, k = e["op"], e["type"]
    if op == "mix":
        return mixed(e)
    t = c["types"][k]
    n, ends, holds = t["name"], heap(c, k), t["holds"]
    a, b = e["names"]
    held = c["types"][holds]["name"] if holds is not None else None
    reads = lists(c, k)
    if op == "new":
        row = ["Alloc"] if t["kind"] in ("LIST", "ONE", "SORTS") else []
        if e["none"] is None:
            return f"({a}: &[i64]) -> {n}", row, f"make{k}({a})"
        return f"({a}: &[i64]) -> Option<{n}>", row, f"if {a}.len() == {e['none']} {{ None }} else {{ Some(make{k}({a})) }}"
    if op == "end":
        return f"({a}: {n}) -> i64", ["Alloc"] if ends or reads else [], f"let all_of = sum{k}(&{a}); {over(c, k, a)} all_of"
    if op == "add":
        return f"({a}: &mut {n}, {b}: i64)", ["Alloc"] if grows(c, k) else [], f"add{k}({a}, {b})"
    if op == "swap":
        return f"({a}: &mut {n}, {b}: &mut {n})", [], f"swap({a}, {b})"
    if op == "take":
        row = ["Alloc"] if ends or reads or grows(c, k) else []
        return f"({a}: &mut {n}, {b}: {n})", row, f"{{ {numbers(c, k, '(&' + b + ')')} for x in ns {{ add{k}(&mut *{a}, *x) }} }}; {over(c, k, b)}"
    if op == "put":
        return f"({a}: &mut {n}, {b}: {held}) -> Option<{held}>", [], f"{a}.held.replace({b})"
    if op == "pull":
        return f"({a}: &mut {n}) -> Option<{held}>", [], f"{a}.held.take()"
    if op == "open":
        return f"({a}: {n}) -> Option<{held}>", ["Alloc"] if heap(c, holds) else [], f"{a}.held.take()"
    if op == "see":
        return f"({a}: &{n}) -> i64", ["Alloc"] if lists(c, holds) else [], f"match &{a}.held {{ Some(one) => sum{holds}(one), None => -1 }}"
    if op == "hit":
        return f"({a}: &{n}, {b}: i64) -> i64", [], f"{a}.n.fetch_add({b}, SeqCst)"
    if op == "call":
        how = {"r": "&", "w": "&mut ", "o": ""}[e["mode"]]
        row = ["Host"] + (["Alloc"] if reads or e["mode"] == "o" and ends or e["mode"] == "w" and grows(c, k) else [])
        of = f"(&{a})" if e["mode"] == "o" else a
        then = {"r": "", "w": f"add{k}({a}, answer);", "o": over(c, k, a)}[e["mode"]]
        return f"({a}: {how}{n}, back: Ptr<u8> in foreign, ctx: u64) -> i64", row, f"let answer = {{ {numbers(c, k, of)} Host.back_to(back, ctx, ns) }}; {then} answer"
    row = ["Alloc"] if reads else []
    ns = numbers(c, k, a)
    one = {
        "len": (f"({a}: &{n}) -> usize", "ns.len()"),
        "at": (f"({a}: &{n}, {b}: usize) -> i64", f"ns.get({b}).copied() ?? -7"),
        "sum": (f"({a}: &{n}) -> i64", "total(ns)"),
        "copy": (f"({a}: &{n}, {b}: &mut [i64]) -> usize", f"for x in ns, i in 0.. {{ if let Some(to) = {b}.get_mut(i) {{ *to = *x }} }}; ns.len()"),
        "name": (f"({a}: &{n}) -> Str", 'match ns.len() { 0 => "", 1 => "one é", _ => "many" }'),
        "risk": (f"({a}: &{n}) -> i64", "catch_panic(|| { let z = 0i64; for x in ns { z += *x }; z }).unwrap_or(-9)"),
        "text": (f"({a}: &{n}, {b}: &[u8]) -> u64", f"let h = total(ns).wrap::<u64>(); for x in {b} {{ h = h *% 31 +% u64::from(*x) }}; h"),
        "over": (f"({a}: &{n}, {b}: i64) -> i64", f"let z = i64::MAX; for _ in 0..ns.len() {{ }}; z + {b}"),
    }
    if op == "more":
        return f"({a}: &{n}, {b}: &{n}) -> i64", row, f"sum{k}({a}) -% sum{k}({b})"
    takes, does = one[op]
    return takes, row + (["Panic"] if op == "over" else []), f"{ns} {does}"


def bits(t, x):
    if t == "f32" or t == "f64":
        return f"{x}.to_bits().wrap::<u64>()"
    if t == "Bool":
        return f"(if {x} {{ 1 }} else {{ 0 }})"
    return f"{x}.wrap::<u64>()"


def mixed(e):
    takes, does = [], []
    for i, (how, t) in enumerate(e["takes"]):
        takes.append(f"p{i}: " + {"plain": t, "view": f"&[{t}]", "mut": f"&mut [{t}]", "array": f"&[{t}; 3]"}[how])
        if how == "plain":
            does.append(f"h = h *% 31 +% {bits(t, f'p{i}')};")
        elif how == "mut":
            does.append(f"for x in p{i} {{ h = h *% 31 +% {bits(t, '(*x)')}; *x = {'1.0' if t[0] == 'f' else '1'} }};")
        else:
            does.append(f"for x in p{i} {{ h = h *% 31 +% {bits(t, '(*x)')} }};")
    return f"({', '.join(takes)}) -> u64", [], "let h = 7u64; " + " ".join(does) + " h"


def weir(c):
    """The library of `c`."""
    used = {e["type"] for e in c["exports"] if e["type"] is not None}
    # One holds only one before it.
    for k in reversed(range(len(c["types"]))):
        if k in used and c["types"][k]["holds"] is not None:
            used.add(c["types"][k]["holds"])
    out = "use std::buf::{Buf};\nuse std::panic::{catch_panic};\nuse std::raw::{ptr_ref};\n\n"
    out += "effect Host { tail fn back_to(f: Ptr<u8> in foreign, ctx: u64, ns: &[i64]) -> i64; }\n"
    out += 'extern "C" fn c_back(f: Ptr<u8> in foreign, ctx: u64, ns: &[i64]) -> i64 with {block} link *f;\n'
    out += "handler ByC: shared link for Host { fn back_to(f, ctx, ns) { c_back(f, ctx, ns) } }\n"
    out += "fn total(ns: &[i64]) -> i64 { let z = 0i64; for x in ns { z +%= *x }; z }\n\n"
    out += "".join(declared(c, k) + "\n" for k in sorted(used))
    for e in c["exports"]:
        takes, row, does = body(c, e)
        link = f' link "{sym(c, e)}"' if e["link"] else ""
        rows = f" with {', '.join(sorted(row))}" if row else ""
        out += f'{docs(e["docs"])}pub export "C" fn {own_name(c, e)}{takes}{rows}{link} {{ {does} }}\n\n'
    return out


# --- the host ---


def ctype(c, k):
    return f"{LIB}_{c['types'][k]['name']}"


def kind(c, k):
    return c["types"][k]["kind"]


def mix_call(c, e, r):
    """A call of a function of numbers, with what it ought to answer worked out here."""
    lines, args, fold = [], [], []
    for i, (how, t) in enumerate(e["takes"]):
        ct, width, signed = SCALARS[t]
        vs = [value(r, t) for _ in range(1 if how == "plain" else 3 if how == "array" else r.randint(0, 4))]
        lines.append(f"{ct} p{i}[] = {{{', '.join(vs or ['0'])}}}; (void)p{i};")
        args += {"plain": [f"p{i}[0]"], "array": [f"p{i}"]}.get(how, [f"p{i}", str(len(vs))] if vs or r.random() < 0.5 else ["NULL", "0"])
        for j in range(len(vs)):
            if t[0] == "f":
                fold.append(f"{{ uint{width}_t b; memcpy(&b, &p{i}[{j}], sizeof b); h = rolled(h, b); }}")
            else:
                fold.append(f"h = rolled(h, (uint64_t)p{i}[{j}]);")
        if how == "mut":
            fold.append(f"was[{i}] = {len(vs)};")
    after = [f"for (int j = 0; j < was[{i}]; j++) SAME(\"a view written\", p{i}[j] == 1, 1);" for i, (how, _) in enumerate(e["takes"]) if how == "mut"]
    return f"{{ {' '.join(lines)} int was[{len(e['takes'])}] = {{0}}; (void)was; uint64_t h = 7; {' '.join(fold)} SAME(\"{sym(c, e)}\", {sym(c, e)}({', '.join(args)}), h); {' '.join(after)} }}"


def value(r, t):
    if t == "Bool":
        return r.choice(["true", "false"])
    if t[0] == "f":
        return r.choice(["0.0", "-0.0", "1.5", "-2.25", "1e30", "3.0e-20"]) + ("f" if t == "f32" else "")
    _, width, signed = SCALARS[t]
    low, high = (-(2 ** (width - 1)), 2 ** (width - 1) - 1) if signed else (0, 2**width - 1)
    n = r.choice([low, high, r.randint(low, high), r.randint(0, 9)])
    return "INT64_MIN" if n == -(2**63) else f"{n}u" if not signed and width == 64 else f"INT64_C({n})"


def helper(c, e):
    """The C function that calls `e` on the slots `a` and `b` where the model allows it, and compares."""
    k, op, f = e["type"], e["op"], sym(c, e)
    if op in ("mix", "over"):
        return ""
    t, T = ctype(c, k), kind(c, k)
    hs = taken(c, e)
    out = f"static void do_{f}(Mine *x, int a, int b, const int64_t *v, int n, Inner inner, int spawn) {{\n"
    out += "    (void)b, (void)v, (void)n, (void)inner, (void)spawn;\n"
    if op == "new":
        got = f"{f}(n ? v : NULL, (size_t)n).handle"
        none = e["none"] if e["none"] is not None else -1
        out += f"    Slot *s = slot(x, {k}, a);\n    if (s->h || s->held) return;\n    uint64_t h = {got};\n"
        out += f"    SAME(\"{f} answers one\", h != 0, n != {none});\n    if (h) *s = (Slot){{h, made({k}, {T}, v, n), 0}};\n}}\n"
        return out
    for name, (how, of) in zip("st", hs):
        at = "a" if name == "s" else "b"
        out += f"    Slot *{name} = slot(x, {of}, {at});\n    if (!may({name}, {int(how != 'r')})) return;\n"
    out += f"    Model *m = s->m;\n    int loose = {T} == ATOMIC && a == SHARED;\n    (void)m, (void)loose;\n"
    H = f"({t}){{s->h}}"
    took = f"x->gone[{k}] = s->h; *s = (Slot){{0}};"
    if op == "len":
        out += f'    SAME("{f}", {f}({H}), m->n);\n'
    elif op == "at":
        out += f'    size_t i = (size_t)(uint64_t)v[0] % (LISTED + 2);\n    int64_t got = {f}({H}, i);\n    if (!loose) SAME("{f}", got, i < (size_t)m->n ? m->v[i] : -7);\n'
    elif op == "sum":
        out += f'    int64_t got = {f}({H});\n    if (!loose) SAME("{f}", got, sum_of(m->v, m->n));\n'
    elif op == "copy":
        out += f'    int64_t to[LISTED + 1];\n    size_t some = (size_t)n * 2;\n    for (int i = 0; i <= LISTED; i++) to[i] = -3;\n    SAME("{f}", {f}({H}, to, some), m->n);\n'
        out += f'    for (size_t i = 0; !loose && i <= LISTED; i++) SAME("what {f} wrote", to[i], i < some && i < (size_t)m->n ? m->v[i] : -3);\n'
    elif op == "more":
        out += f'    int64_t got = {f}({H}, ({t}){{t->h}});\n    if (!loose && !({T} == ATOMIC && b == SHARED)) SAME("{f}", got, sum_of(m->v, m->n) - sum_of(t->m->v, t->m->n));\n'
    elif op == "name":
        out += f'    const char *is = m->n == 0 ? "" : m->n == 1 ? "one é" : "many";\n    SAME("{f}", strcmp({f}({H}), is), 0);\n'
    elif op == "risk":
        out += f'    int64_t z = 0;\n    for (int i = 0; i < m->n; i++) if (__builtin_add_overflow(z, m->v[i], &z)) {{ z = -9; break; }}\n    int64_t got = {f}({H});\n    if (!loose) SAME("{f}", got, z);\n'
    elif op == "text":
        out += f'    const uint8_t *text = (const uint8_t *)"some text";\n    size_t some = (size_t)n + 3;\n    uint64_t h = sum_of(m->v, m->n);\n    for (size_t i = 0; i < some; i++) h = rolled(h, text[i]);\n    uint64_t got = {f}({H}, text, some);\n    if (!loose) SAME("{f}", got, h);\n'
    elif op == "add":
        out += f"    if (!room(m, {T}, 1)) return;\n    {f}({H}, v[0]);\n    plus(m, {T}, v[0]);\n"
    elif op == "hit":
        out += f'    int64_t x0 = v[0] % 1000, got = {f}({H}, x0);\n    if (loose) hits[{k}] += x0;\n    else {{ SAME("{f}", got, m->v[0]); plus(m, ATOMIC, x0); }}\n'
    elif op == "swap":
        out += f"    if (s == t) return;\n    {f}({H}, ({t}){{t->h}});\n    s->m = t->m;\n    t->m = m;\n"
    elif op == "take":
        out += f"    if (s == t || !room(m, {T}, t->m->n)) return;\n    Model *o = t->m;\n    uint64_t h = t->h;\n    x->gone[{k}] = h;\n    *t = (Slot){{0}};\n"
        out += f"    for (int i = 0; i < o->n; i++) plus(m, {T}, o->v[i]);\n    {f}({H}, ({t}){{h}});\n    done(o);\n"
    elif op == "put":
        o = hs[1][1]
        out += f"    Model *in = t->m, *was = m->kid;\n    uint64_t h = t->h;\n    x->gone[{o}] = h;\n    *t = (Slot){{0}};\n    m->kid = in;\n"
        out += f'    uint64_t got = {f}({H}, ({ctype(c, o)}){{h}}).handle;\n    SAME("{f} answers one", got != 0, was != NULL);\n    if (got) *t = (Slot){{got, was, 0}};\n'
    elif op in ("pull", "open"):
        o = c["types"][k]["holds"]
        out += f"    Slot *to = NULL;\n    for (int i = 0; i < OWN; i++) if (!x->s[{o}][i].h && !x->s[{o}][i].held) to = &x->s[{o}][i];\n    if (!to) return;\n"
        out += "    Model *was = m->kid;\n    m->kid = NULL;\n    uint64_t h = s->h;\n"
        if op == "open":
            out += f"    {took}\n    done(m);\n"
        out += f'    uint64_t got = {f}(({t}){{h}}).handle;\n    SAME("{f} answers one", got != 0, was != NULL);\n    if (got) *to = (Slot){{got, was, 0}};\n'
    elif op == "see":
        out += f'    SAME("{f}", {f}({H}), m->kid ? (int64_t)sum_of(m->kid->v, m->kid->n) : -1);\n'
    elif op == "end":
        out += f'    uint64_t h = s->h;\n    {took}\n    SAME("{f}", {f}(({t}){{h}}), sum_of(m->v, m->n));\n    done(m);\n'
    elif op == "call":
        how = e["mode"]
        if how == "w":
            out += f"    if (!room(m, {T}, 1)) return;\n"
        out += "    Call c = {x, inner, spawn, m->n, {0}, v[0]};\n    memcpy(c.v, m->v, sizeof c.v);\n    uint64_t h = s->h;\n"
        out += {"r": "    if (a != SHARED) s->held++;\n", "w": "    s->held = -1;\n", "o": f"    {took}\n"}[how]
        # What others add to a shared one meanwhile is not known here.
        back = "loose ? loose_back : back" if T == "ATOMIC" else "back"
        out += f'    SAME("{f}", {f}(({t}){{h}}, (uint8_t *)(uintptr_t)({back}), (uint64_t)(uintptr_t)&c), v[0]);\n'
        out += {"r": "    if (a != SHARED) s->held--;\n", "w": f"    s->held = 0;\n    plus(m, {T}, v[0]);\n", "o": "    done(m);\n"}[how]
    return out + "}\n"


WHY = {"null": "of no value", "ended": "of a value that is gone", "slot": "of no value", "type": "of a value of another type", "twice": "in use", "held": "in use"}


def wrongly(c, op):
    """The C function of a call that the library has to refuse."""
    by = {e["id"]: e for e in c["exports"]}
    if op["e"] not in by:
        return None
    e = by[op["e"]]
    hs, f, how, at = taken(c, e), sym(c, e), op["how"], op["at"]
    new = {x["type"]: x for x in c["exports"] if x["op"] == "new"}
    end = {x["type"]: x for x in c["exports"] if x["op"] == "end"}
    need = {k for _, k in hs} | ({op["other"]} if how == "type" else set())
    if not need <= set(new) or how == "ended" and hs[at][1] not in end:
        return None

    def fresh(k):
        return f"{sym(c, new[k])}((const int64_t[]){{5, 6}}, 2).handle"

    out = f"static void wrong_{op['n']}(Mine *x) {{\n    (void)x;\n    if (wrong != {op['n']}) return;\n"
    for i, (_, k) in enumerate(hs):
        out += f"    uint64_t h{i} = {fresh(k)};\n"
    say = at
    if how == "null":
        out += f"    h{at} = 0;\n"
    elif how == "ended":
        k = hs[at][1]
        out += f"    if (x->gone[{k}]) h{at} = x->gone[{k}]; else {sym(c, end[k])}(({ctype(c, k)}){{h{at}}});\n"
    elif how == "gone":
        out += f"    h{at} ^= (uint64_t)1 << {32 + op['bit']};\n"
    elif how == "slot":
        out += f"    h{at} |= 50000000;\n"
    elif how == "type":
        out += f"    h{at} = {fresh(op['other'])};\n"
    elif how == "foreign":
        k = hs[at][1]
        out += f"    {ctype(c, k)} (*make)(const int64_t *, size_t) = ({ctype(c, k)} (*)(const int64_t *, size_t))foreign(\"{sym(c, new[k])}\");\n"
        out += f"    h{at} = make((const int64_t[]){{5, 6}}, 2).handle;\n"
    elif how == "twice":
        out += "    h1 = h0;\n"
        say = 1
    elif how == "held":
        k, alone = hs[at][1], int(hs[at][0] != "r")
        out += f"    h{at} = 0;\n    for (int i = 0; i < OWN; i++) if ({'x->s[%d][i].held' % k if alone else 'x->s[%d][i].held < 0' % k}) h{at} = x->s[{k}][i].h;\n    if (!h{at}) return;\n"
    if how == "over":
        out += '    starts = 1;\n    expect = "integer overflow at ";\n'
    elif how in ("gone", "foreign"):
        out += f'    expect = "{f}: `{e["names"][say]}` is a handle of a value that is gone";\n    or_else = "{f}: `{e["names"][say]}` is a handle of no value";\n'
    else:
        out += f'    expect = "{f}: `{e["names"][say]}` is a handle {WHY[how]}";\n'
    args = [f"({ctype(c, k)}){{h{i}}}" for i, (_, k) in enumerate(hs)]
    args += {"at": ["0"], "copy": ["NULL", "0"], "text": ["NULL", "0"], "add": ["1"], "hit": ["1"], "over": ["1"], "call": ["(uint8_t *)(uintptr_t)back", "0"]}.get(e["op"], [])
    return out + f"    {f}({', '.join(args)});\n    unheard();\n}}\n"


def host(c):
    """The host of `c`."""
    by = {e["id"]: e for e in c["exports"]}
    out = f'#include "{LIB}.h"\n#define TYPES {len(c["types"])}\n#include "host.h"\n\n'
    out += f"void {LIB}_panic(const uint8_t *msg, size_t len) {{ heard(msg, len); }}\n\n"
    out += "static int64_t loose_back(uint64_t ctx, const int64_t *v, size_t n) {\n    Call *c = (Call *)(uintptr_t)ctx;\n    memcpy(c->v, v, n * sizeof *v);\n    return back(ctx, v, n);\n}\n\n"
    out += "".join(helper(c, e) + "\n" for e in c["exports"])
    fns = []

    def script_of(ops, name):
        lines = []
        for op in ops:
            if op["do"] == "give":
                lines.append(f"give(x, {op['type']}, {op['s']});")
            elif op["do"] == "wrong":
                text = wrongly(c, op)
                if text:
                    fns.append(text)
                    lines.append(f"wrong_{op['n']}(x);")
            elif op["e"] in by:
                e = by[op["e"]]
                if e["op"] == "mix":
                    lines.append(mix_call(c, e, random.Random(str(op["v"]))))
                    continue
                inner = "NULL"
                if op.get("inner"):
                    inner = f"{name}_{len(fns)}"
                    fns.append("")
                    script_of(op["inner"], inner)
                s = op["s"] + [0]
                lines.append(f"do_{sym(c, e)}(x, {s[0]}, {s[1]}, {array(op['v'])}, {len(op['v'])}, {inner}, {int(op.get('spawn', False))});")
        fns.append(f"static void {name}(Mine *x) {{\n    (void)x;\n" + "".join(f"    {l}\n" for l in lines) + "}\n")

    script_of(c["before"], "before")
    for i, ops in enumerate(c["threads"]):
        script_of(ops, f"thread{i}")
    script_of(c["after"], "after")
    ends = {e["type"]: sym(c, e) for e in c["exports"] if e["op"] == "end"}
    fns.append("static void clear(Mine *x) {\n    (void)x;\n" + "".join(f"    for (int i = 0; i < OWN; i++) do_{f}(x, i, 0, NULL, 0, NULL, 0);\n" for f in ends.values()) + "}\n")
    out += "\n".join(f for f in fns if f)
    n = len(c["threads"])
    runs = "".join(f"static void *run{i}(void *arg) {{ (void)arg; Mine x = {{0}}; for (int i = 0; i < {c['rounds']}; i++) thread{i}(&x); clear(&x); return NULL; }}\n" for i in range(n))
    out += f"\n{runs}\nint main(int argc, char **argv) {{\n    wrong = argc > 1 ? atoi(argv[1]) : 0;\n    (void)give, (void)foreign, (void)loose_back, (void)room, (void)made, (void)plus;\n    static Mine x;\n    before(&x);\n"
    if n:
        out += f"    pthread_t t[{n}];\n" + "".join(f"    if (pthread_create(&t[{i}], NULL, run{i}, NULL)) return 9;\n" for i in range(n))
        out += f"    for (int i = 0; i < {n}; i++) pthread_join(t[i], NULL);\n"
    out += "    after(&x);\n    clear(&x);\n"
    for k, f in ends.items():
        out += f"    for (int i = 0; i < 2; i++) {{\n        Slot *s = i ? &shared[{k}] : mail[{k}];\n        if (!s || !s->h) continue;\n"
        if kind(c, k) == "ATOMIC":
            out += f"        if (i) plus(s->m, ATOMIC, hits[{k}]);\n"
        out += f"        x.s[{k}][0] = *s;\n        do_{f}(&x, 0, 0, NULL, 0, NULL, 0);\n    }}\n"
    if all(e["type"] in ends for e in c["exports"] if e["type"] is not None) and all(t["holds"] is None or t["holds"] in ends for k, t in enumerate(c["types"]) if k in ends):
        for k, t in enumerate(c["types"]):
            if k in ends and t["drop"]:
                out += f'    SAME("how many {t["name"]} ended", ends{k}(), ended[{k}]);\n'
    return out + "    compared_to(\"compared\");\n    return 0;\n}\n"
