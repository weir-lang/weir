#!/usr/bin/env python3
"""Synthesizes a library growing one dimension at a time (check-scaling.md).

gen.py K V F S stmt pub
  K     enums in a cycle (T0 -> T1 -> ... -> T0), each with V variants
  F     functions
  S     statements per function
  stmt  plain | q (a `?` exit each) | q0 (a `?` in a condition, no new local) | lets (a new
        local each, no `?`) | nest (calls nested S deep, one statement) | arm (one match of S
        arms) | loopnest (S `while` loops nested, a statement in each) | loop (one `while`
        loop of S statements)
  pub   0 | 1: functions `pub`
"""
import sys

K, V, F, S = (int(a) for a in sys.argv[1:5])
stmt, pub = sys.argv[5], sys.argv[6] == "1"
o = []
o.append("use std::buf::{Buf};\nuse std::string::{String};\n")
o.append("pub struct PErr {\n    pub at: usize,\n    pub msg: String,\n}\n")
o.append("pub struct P {\n    pub pos: usize,\n    pub toks: Buf<u8>,\n}\n")
o.append("""impl P {
    pub fn next(&mut self) -> Result<u8, PErr> with Alloc, Panic {
        if self.toks.len() <= self.pos {
            return Err(PErr { at: self.pos, msg: String::from_str("eof") })
        };
        self.pos += 1;
        Ok(self.toks[self.pos - 1])
    }
    pub fn peek(&self) -> u8 {
        if self.toks.len() <= self.pos { return 0 };
        self.toks[self.pos]
    }
}
""")
for k in range(K):
    nxt = (k + 1) % K
    vs = []
    for v in range(V):
        m = v % 4
        if m == 0:
            vs.append(f"    T{k}v{v}(Box<T{nxt}>),")
        elif m == 1:
            vs.append(f"    T{k}v{v}(Buf<T{k}>),")
        elif m == 2:
            vs.append(f"    T{k}v{v}(String, u64),")
        else:
            vs.append(f"    T{k}v{v}(Option<Box<T{nxt}>>, Buf<T{nxt}>),")
    o.append(f"pub enum T{k} {{\n" + "\n".join(vs) + "\n}\n")
P = "pub " if pub else ""
for f in range(F):
    body = ["    let xs: Buf<T0> = Buf::new();", "    let h = p.next()?;"]
    if stmt == "plain":
        for s in range(S):
            body.append(f"    if p.peek() == {s % 200} {{ xs.push(T0v2(String::from_str(\"s\"), {s})) }};")
    elif stmt == "q":
        for s in range(S):
            body.append(f"    let c{s} = p.next()?;")
            body.append(f"    if c{s} == {s % 200} {{ xs.push(T0v2(String::from_str(\"s\"), {s})) }};")
    elif stmt == "q0":
        for s in range(S):
            body.append(f"    if p.next()? == {s % 200} {{ xs.push(T0v2(String::from_str(\"s\"), {s})) }};")
    elif stmt == "lets":
        for s in range(S):
            body.append(f"    let c{s} = p.peek();")
            body.append(f"    if c{s} == {s % 200} {{ xs.push(T0v2(String::from_str(\"s\"), {s})) }};")
    elif stmt == "loopnest":
        for s in range(S):
            body.append("    " * (s + 1) + f"while p.peek() == {s % 200} {{")
            body.append("    " * (s + 2) + f"xs.push(T0v2(String::from_str(\"s\"), {s}));")
        for s in reversed(range(S)):
            body.append("    " * (s + 1) + "};")
    elif stmt == "loop":
        body.append("    while p.peek() == 0 {")
        for s in range(S):
            body.append(f"        if p.peek() == {s % 200} {{ xs.push(T0v2(String::from_str(\"s\"), {s})) }};")
        body.append("    };")
    elif stmt == "nest":
        e = "0"
        for s in range(S):
            e = f"w({e})"
        body.append(f"    let n = {e};")
        body.append("    xs.push(T0v2(String::from_str(\"s\"), n));")
    elif stmt == "arm":
        body.append("    match h {")
        for s in range(S):
            body.append(f"        {s % 250} => xs.push(T0v2(String::from_str(\"a\"), {s})),")
        body.append("        _ => {}")
        body.append("    };")
    body.append("    Ok(T0v1(xs))")
    o.append(f"{P}fn g{f}(p: &mut P) -> Result<T0, PErr> with Alloc, Panic {{\n" + "\n".join(body) + "\n}\n")
if stmt == "nest":
    o.append("fn w(n: u64) -> u64 {\n    n\n}\n")
print("\n".join(o))
