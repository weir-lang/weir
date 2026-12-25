effect Rd { tail op peek() -> &Int; tail op bump() -> Unit; }
handler H(n: Int) for Rd shared { tail peek() { &self.n } tail bump() { event("bump") } }
pub fn look[e: Rd]() -> &Int { e.peek() }
pub fn quiet[c: Rd terminates]() -> Unit { c.bump() }
pub fn rowed[c: Rd row { Signal }]() -> Unit { c.bump() }
pub fn moveable[e: Rd portable]() -> Unit { e.bump() }
pub fn held[e: Rd](g: fn() -> Unit) -> Int { let p = e.peek(); g(); *p }
fn main() -> Int { with e = H(1) { quiet[e](); rowed[e](); moveable[e](); let r = look[e](); held[e](|| -> Unit { () }) +% *r } }
