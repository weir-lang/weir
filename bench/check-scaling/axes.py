#!/usr/bin/env python3
"""One function growing along one axis (check-scaling.md "Per-function axes").

axes.py AXIS N
  stmts     N `if` statements
  qexits    N `?` exits, each binding a new local
  q0        N `?` exits in conditions, no new local
  lets      N new locals, no `?`
  loans     N shared borrows live at once (N locals, N borrows, N reads)
  blocks    N nested blocks, a statement in each (N <= 400: the parser nests 1,000 levels)
  arms      one `match` of N arms
  generic   N calls of a generic function, each at its own struct type
  handlers  N handler installs (`with F { op() }`)
  calls     N calls of one function
"""
import sys

axis, N = sys.argv[1], int(sys.argv[2])
o = ["use std::buf::{Buf};\nuse std::string::{String};\n"]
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
o.append("pub enum T0 {\n    A(Box<T0>),\n    B(Buf<T0>),\n    C(String, u64),\n    D(Option<Box<T0>>, Buf<T0>),\n}\n")
push = 'xs.push(C(String::from_str("s"), {s}))'
b = ["    let xs: Buf<T0> = Buf::new();", "    let h = p.next()?;"]
if axis == "stmts":
    for s in range(N):
        b.append(f"    if p.peek() == {s % 200} {{ {push.format(s=s)} }};")
elif axis == "qexits":
    for s in range(N):
        b.append(f"    let c{s} = p.next()?;")
        b.append(f"    if c{s} == {s % 200} {{ {push.format(s=s)} }};")
elif axis == "q0":
    for s in range(N):
        b.append(f"    if p.next()? == {s % 200} {{ {push.format(s=s)} }};")
elif axis == "lets":
    for s in range(N):
        b.append(f"    let c{s} = p.peek();")
        b.append(f"    if c{s} == {s % 200} {{ {push.format(s=s)} }};")
elif axis == "loans":
    for s in range(N):
        b.append(f"    let a{s}: u64 = {s};")
    for s in range(N):
        b.append(f"    let r{s} = &a{s};")
    b.append("    let t: u64 = 0;")
    for s in range(N):
        b.append(f"    t = t + *r{s};")
    b.append(f"    {push.format(s='t')};")
elif axis == "blocks":
    for s in range(N):
        b.append("    " * (s + 1) + "{")
        b.append("    " * (s + 2) + f"if p.peek() == {s % 200} {{ {push.format(s=s)} }};")
    for s in reversed(range(N)):
        b.append("    " * (s + 1) + "};")
elif axis == "arms":
    b.append("    match p.pos {")
    for s in range(N):
        b.append(f"        {s} => {push.format(s=s)},")
    b.append("        _ => {}")
    b.append("    };")
elif axis == "generic":
    for s in range(N):
        o.append(f"pub struct G{s} {{\n    pub v: u64,\n}}\n")
    o.append("fn id<T>(x: T) -> T {\n    x\n}\n")
    for s in range(N):
        b.append(f"    let g{s} = id(G{s} {{ v: {s} }});")
        b.append(f"    {push.format(s=f'g{s}.v')};")
elif axis == "handlers":
    o.append("effect E {\n    fn op() -> u64;\n}\n")
    o.append("handler F for E {\n    fn op() {\n        1\n    }\n}\n")
    for s in range(N):
        b.append(f"    let w{s} = with F {{ op() }};")
        b.append(f"    {push.format(s=f'w{s}')};")
elif axis == "calls":
    o.append("fn w(n: u64) -> u64 {\n    n\n}\n")
    for s in range(N):
        b.append(f"    {push.format(s=f'w({s})')};")
else:
    sys.exit(f"unknown axis {axis}")
b.append("    Ok(B(xs))")
o.append("fn g(p: &mut P) -> Result<T0, PErr> with Alloc, Panic {\n" + "\n".join(b) + "\n}\n")
print("\n".join(o))
