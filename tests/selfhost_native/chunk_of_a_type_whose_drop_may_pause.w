effect E { linear op a() -> Int; fallible op b() -> Int; }
handler H for E { linear a() cont k { resume k(1) } tail b() { 2 } }
handler Log[up: Alloc] for Alloc shared region up { tail alloc(l: Layout) { event("a"); up.alloc(l) } tail free(p: Mem[_]) { event("f"); up.free(p) } tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) } }
struct S: destruct { n: Int } drop[c: E] { let x = c.b(); forget x; }
enum O<T: destruct>: destruct { No, Yes(T) }
struct D<T: destruct>: destruct { o: O<T>, n: Int }
fn end<T: destruct drops {c}>[c: E](v: T) -> Unit { destroy[c] v; }
fn f[c: E, al: Alloc](d: Int) -> Int { if d <= 0 { return 0 } else { () }; end<S>[c](S { n: d }); let y = f[c, al](d -% 1); y +% 1 }
fn g[c: E, al: Alloc](d: Int) -> Int { if d <= 0 { return 0 } else { () }; let s = D<S> { o: Yes<S>(S { n: d }), n: 1 }; let y = g[c, al](d -% 1); destroy[c] s; y }
fn main[al0: Alloc]() -> Int { with al = Log[al0] { with e = H { let x = g[e, al](2); event("then"); let y = f[e, al](2); x +% y } } }
