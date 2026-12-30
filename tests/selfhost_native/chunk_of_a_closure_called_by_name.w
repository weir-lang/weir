effect E { linear op a() -> Int; fallible op b() -> Int; }
handler H for E { linear a() cont k { resume k(1) } tail b() { 2 } }
handler Log[up: Alloc] for Alloc shared region up { tail alloc(l: Layout) { event("a"); up.alloc(l) } tail free(p: Mem[_]) { event("f"); up.free(p) } tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) } }
fn f[c: E, al: Alloc](d: Int) -> Int { if d <= 0 { return 0 } else { () }; let k = fn[e: E] || -> Int { e.a() }; let x = k[c](); let y = f[c, al](d -% 1); x +% y }
fn g[c: E, al: Alloc](d: Int) -> Int { if d <= 0 { return 0 } else { () }; let k = fn[e: E] || -> Int { e.b() }; let x = k[c](); let y = g[c, al](d -% 1); x +% y }
fn h[c: E, al: Alloc](d: Int) -> Int { if d <= 0 { return 0 } else { () }; let k = || -> Int { c.a() }; let x = k(); let y = h[c, al](d -% 1); x +% y }
fn main[al0: Alloc]() -> Int { with al = Log[al0] { with e = H { let x = g[e, al](2); event("then"); let y = f[e, al](2); event("then"); let z = h[e, al](2); x +% y +% z } } }
