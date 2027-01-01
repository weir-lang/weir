// corpus.md §5.W.17 R-override-keeps-a-capability-s-borrow ❌ R-Override: a function that runs at a type that holds a borrow stores in it what an op of another capability lends

// `Same__keep` writes `s` and reads what `c` lends, so its interface has both; that the one may come to lie in the other its caller, which hands it one borrow and no more, is not told (clause 7).
// --- shared setup ---
effect Same<Self_> { tail op same(__self: &Self_, o: &Self_) -> Bool row {}; tail op bump(__self: &mut Self_) -> Unit row {}; }
effect Src { tail op cur() -> &Int; }
handler Has(n: Int) for Src { tail cur() { &self.n } }
// --- case ---
//~ ERROR R-Override @14
//~ UNCHECKED violation object-liveness
struct Slot: forget { n: Int, r: &Int }
handler Same__Slot for Same<Slot> shared { tail same(__self: &Slot, o: &Slot) { true } tail bump(__self: &mut Slot) { __self.n = 2 } }
fn Same__keep<Self_: forget>[Same: Same<Self_> row {diverge}, c: Src](s: &mut Self_) -> Int { Same.bump(&mut *s); let p = c.cur(); *p }
fn Same__Slot__keep[Same: Same<Slot> row {diverge}, c: Src](s: &mut Slot) -> Int { s.r = c.cur(); 0 }
canon Same<Slot> = Same__Slot { Same__keep = Same__Slot__keep };
fn wide<T: forget>[Same: Same<T> row {diverge}](s: &mut T) -> Unit { with c = Has(5) { let _ = Same__keep<T>[Same, c](s); } }
fn main() -> Int { let one = 1; let s = Slot { n: 1, r: &one }; { with h = canon Same<Slot> { wide<Slot>[h](&mut s) } }; *s.r }
