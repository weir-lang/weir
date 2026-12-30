effect E { linear op a() -> Int; fallible op b() -> Int; }
handler H for E { linear a() cont k { resume k(1) } tail b() { 2 } }
handler Log[up: Alloc] for Alloc shared region up { tail alloc(l: Layout) { event("a"); up.alloc(l) } tail free(p: Mem[_]) { event("f"); up.free(p) } tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) } }
fn run[c: E](k: fn[e: E]() -> Int) -> Int { k[c]() }
fn f[c: E, al: Alloc](d: Int) -> Int { if d <= 0 { return 0 } else { () }; let x = run[c](fn[e: E] || -> Int { e.b() }); let y = f[c, al](d -% 1); x +% y }
fn twice(k: fn() -> Int) -> Int { k() +% k() }
fn g[c: E, al: Alloc](d: Int) -> Int { if d <= 0 { return 0 } else { () }; let x = twice(|| -> Int { c.b() }); let y = g[c, al](d -% 1); x +% y }
fn main[al0: Alloc]() -> Int { with al = Log[al0] { with e = H { let x = g[e, al](2); event("then"); let y = f[e, al](2); x +% y } } }
