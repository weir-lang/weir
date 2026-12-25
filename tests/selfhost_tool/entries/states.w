effect Rd { tail op peek() -> &Int; tail op bump() -> Unit; }
struct P: forget { a: &Int, b: Int }
pub fn a[e: Rd](x: &Int, c: Bool) -> &Int { if c { return x } else { () }; e.peek() }
pub fn b[e: Rd]() -> P { P { a: e.peek(), b: 1 } }
pub fn c[e: Rd]() -> Option<&Int> { Some<&Int>(e.peek()) }
pub fn d[e: Rd, f: Rd](c: Bool) -> &Int { if c { e.peek() } else { f.peek() } }
pub fn g[e: Rd]() -> Int { let p = e.peek(); *p }
pub fn h[e: Rd](g: fn() -> Unit) -> &Int { g(); let p = e.peek(); g(); p }
pub fn i[e: Rd](g: fn() -> Unit) -> Unit { g(); e.bump(); g(); }
pub fn j[e: Rd](g: fn(&Int) -> Unit) -> Unit { let p = e.peek(); g(p) }
pub fn k[e: Rd](g: fn(&Int) -> Unit) -> Unit { g(e.peek()); e.bump() }
fn main() -> Int { 1 }
