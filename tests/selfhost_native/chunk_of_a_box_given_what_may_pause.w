effect E { linear op a() -> Int; fallible op b() -> Int; }
handler H for E { linear a() cont k { resume k(1) } tail b() { 2 } }
handler Log[up: Alloc] for Alloc shared region up { tail alloc(l: Layout) { event("a"); up.alloc(l) } tail free(p: Mem[_]) { event("f"); up.free(p) } tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) } }
fn main[al0: Alloc]() -> Int { with al = Log[al0] { with e = H { let k = dyn[al0] fn[c: E, a: Alloc] || -> Int { c.b() }; let x = k[e, al](); destroy[al0] k; x } } }
