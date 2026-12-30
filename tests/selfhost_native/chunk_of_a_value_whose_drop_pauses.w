effect E { linear op a() -> Int; fallible op b() -> Int; }
handler H for E { linear a() cont k { resume k(1) } tail b() { 2 } }
handler Log[up: Alloc] for Alloc shared region up { tail alloc(l: Layout) { event("a"); up.alloc(l) } tail free(p: Mem[_]) { event("f"); up.free(p) } tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) } }
struct S: destruct { n: Int } drop[c: E] { let x = c.a(); forget x; }
struct N: destruct { n: Int } drop[c: E] { let x = c.b(); forget x; }
enum O<T: destruct>: destruct { No, Yes(T) }
struct D<T: destruct>: destruct { o: O<T>, n: Int }
struct Two: destruct { s: S, m: N }
fn made<T: destruct>(v: T) -> D<T> { D<T> { o: Yes<T>(v), n: 1 } }
fn f[c: E, al: Alloc](d: Int) -> Int { if d <= 0 { return 0 } else { () }; let s = made<S>(S { n: d }); let y = f[c, al](d -% 1); match s { D(o, n) => match o { No => y, Yes(t) => { destroy[c] t; y } } } }
fn g[c: E, al: Alloc](d: Int) -> Int { if d <= 0 { return 0 } else { () }; let s = made<N>(N { n: d }); let y = g[c, al](d -% 1); destroy[c] s; y }
fn h[c: E, al: Alloc](d: Int) -> Int { if d <= 0 { return 0 } else { () }; let t = Two { s: S { n: d }, m: N { n: d } }; let y = h[c, al](d -% 1); match t { Two(s, m) => { destroy[c] m; with o = H { destroy[o] s; }; y } } }
fn main[al0: Alloc]() -> Int { with al = Log[al0] { with e = H { let x = g[e, al](2); event("then"); let y = f[e, al](2); event("then"); let z = h[e, al](2); x +% y +% z } } }
