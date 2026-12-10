// corpus.md §5.L.14 R-with-never-fallible-abort-ty ❌ W-Type

// That `with`'s value is the `abort` value's type, `Int`, not `Bool`. The `with` value of a diverging body is the `abort` value's type, `Int`, not `Bool`.
//~ ERROR W-Type @7
effect Fx { fallible op fx(x: Int) -> Int; }
handler Stop for Fx { fallible fx(x: Int) { abort(x) } }
fn main() -> Int { let b: Bool = with c = Stop { loop { c.fx(7); } }; 0 }
//| fn main() -> Int { let b: Bool = with c = Stop { loop { c.fx(7); } }; 0 }
