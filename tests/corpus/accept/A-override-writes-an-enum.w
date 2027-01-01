// corpus.md §5.W.17 A-override-writes-an-enum ✅ R-Override: a function that writes the whole of what an `&mut` points to runs for one that says it writes everything there, at a type whose shape that changes

// `Same__reset` says `writes through s: everything`, which ends every loan of what `s` points to, those into a payload too, so that `Slot` has a shape is nothing a caller was not told (clause 5). Value 7.
// --- shared setup ---
effect Same<Self_> { tail op same(__self: &Self_, o: &Self_) -> Bool row {}; tail op bump(__self: &mut Self_) -> Unit row {}; }
enum Slot: forget copy { N, S(Int) }
// --- case ---
//~ OUTCOME value 7
handler Same__Slot for Same<Slot> shared { tail same(__self: &Slot, o: &Slot) { true } tail bump(__self: &mut Slot) { *__self = S(1) } }
fn Same__reset<Self_: forget>[Same: Same<Self_> row {diverge}](s: &mut Self_) -> Unit { Same.bump(&mut *s) }
fn Same__Slot__reset[Same: Same<Slot> row {diverge}](s: &mut Slot) -> Unit { *s = S(7) }
canon Same<Slot> = Same__Slot { Same__reset = Same__Slot__reset };
fn main() -> Int { let s = N; { with h = canon Same<Slot> { Same__reset<Slot>[h](&mut s) } }; match s { N => 0, S(p) => p } }
