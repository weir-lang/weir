effect Rd { tail op peek() -> &Int; tail op bump() -> Unit; }
pub fn look[e: Rd]() -> &Int { e.peek() }
pub fn held[e: Rd](g: fn() -> Unit) -> Int { let p = e.peek(); g(); *p }
pub fn held2[e: Rd](g: fn() -> Unit) -> Int { held[e](g) }
pub fn held3[e: Rd](g: fn() -> Unit) -> Int { held[e](|| -> Unit { g() }) }
pub fn look2[e: Rd]() -> &Int { look[e]() }
fn main() -> Int { 1 }
