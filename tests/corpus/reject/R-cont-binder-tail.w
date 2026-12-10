// corpus.md §5.L.18 R-cont-binder-tail ❌ W-Cont

// A `tail` clause binds no continuation: returning resumes. The binder is not typed `Cont`, so no R-Linear follows.
//~ ERROR W-Cont @6
effect Get { tail op get() -> Int; }
handler H for Get { tail get() cont k { 1 } }
fn main() -> Int { with g = H { g.get() } }
//| handler H for Get { tail get() cont k { 1 } }
