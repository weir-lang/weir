effect E { linear op a() -> Int; fallible op b() -> Int; }
handler H for E { linear a() cont k { resume k(1) } tail b() { 2 } }
handler Log[up: Alloc] for Alloc shared region up { tail alloc(l: Layout) { event("a"); up.alloc(l) } tail free(p: Mem[_]) { event("f"); up.free(p) } tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) } }
fn f[c: E, al: Alloc](d: Int) -> Int { if d <= 0 { return c.b() } else { () }; if d == 9 { c.a() } else { let x = f[c, al](d -% 1); x +% 1 } }
fn odd[c: E, al: Alloc](d: Int) -> Int { if d <= 0 { return 0 } else { () }; let x = even[c, al](d -% 1); x +% 1 }
fn even[c: E, al: Alloc](d: Int) -> Int { if d <= 0 { return c.a() } else { () }; let x = odd[c, al](d -% 1); x +% 1 }
fn main[al0: Alloc]() -> Int { with al = Log[al0] { with h = H { let x = f[h, al](2); event("then"); let y = odd[h, al](2); x +% y } } }
