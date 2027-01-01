// corpus.md §5.W.17 R-override-stores-a-borrow ❌ R-Override: a type that holds a borrow may keep in itself another argument's, which the declaration of what it runs for does not say

// `Same__keep`'s caller knows of `Self_` what `Same`'s ops do with one, and none stores: after `keep(&mut s, &n)` it may end `n` (clause 7).
// --- shared setup ---
effect Same<Self_> { tail op same(__self: &Self_, o: &Self_) -> Bool row {}; }
fn Same__twice<Self_>[Same: Same<Self_> row {diverge}](a: &Self_, b: &Self_) -> Bool { event("trait"); if Same.same(a, b) { Same.same(b, a) } else { false } }
handler Same__u8 for Same<u8> shared { tail same(__self: &u8, o: &u8) { *__self == *o } }
// --- case ---
//~ ERROR R-Override @13
struct Slot: forget { r: &Int }
handler Same__Slot for Same<Slot> shared { tail same(__self: &Slot, o: &Slot) { true } }
fn Same__keep<Self_>[Same: Same<Self_> row {diverge}](s: &mut Self_, n: &Int) -> Unit { let _ = Same.same(&*s, &*s); }
fn Same__Slot__keep[Same: Same<Slot> row {diverge}](s: &mut Slot, n: &Int) -> Unit { s.r = n; }
canon Same<Slot> = Same__Slot { Same__keep = Same__Slot__keep };
fn Same__u8__twice[Same: Same<u8> row {diverge}](a: &u8, b: &u8) -> Bool { true }
canon Same<u8> = Same__u8 { Same__twice = Same__u8__twice };
fn main() -> Int { 0 }
