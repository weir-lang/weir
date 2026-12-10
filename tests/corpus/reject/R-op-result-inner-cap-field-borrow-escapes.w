// corpus.md §5.K.48 R-op-result-inner-cap-field-borrow-escapes ❌ R-Escape: an op result that passes on what its Δ_inst capability's op returns of what that handler's fields borrow borrows `x`, which dies before it is read
// (kills `src/check/handlers.rs:2259:29: replace || with && in Checker<'p>::cap_lends`, `src/check/handlers.rs:2259:39: replace || with && in Checker<'p>::cap_lends`) `In.peek` declares `&{}`, so its result may borrow only what `I`'s fields borrow (`deps`): `cap_lends` counts that, so `O.look`'s result may hold it, and it holds `x`.
//~ ERROR R-Escape @9
//~ UNCHECKED violation borrow-liveness
effect In { tail op peek() -> &{} Int; }
handler I(r: &Int) for In { tail peek() { self.r } }
effect Out { tail op look() -> &Int; }
handler O[i: In] for Out { tail look() { i.peek() } }
fn main() -> Int { let p = { let x = 4; with i = I(&x) { with o = O[i] { o.look() } } }; *p }
