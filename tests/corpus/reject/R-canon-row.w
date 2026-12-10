// corpus.md §5.W.17 R-canon-row ❌ R-Canon

// `Eq`'s ops have an empty row, so an installation supplies no capability; `EqInt` takes `al: Alloc`, outside the row (R-Canon clause 2). Static only.
// --- shared setup ---
effect Eq<Self_> { tail op eq(__self: &Self_, o: &Self_) -> Bool; }
handler EqInt[al: Alloc] for Eq<Int> {
    tail eq(__self: &Int, o: &Int) { alloc_raw<Int>[al](1usize); *__self == *o }
}
// --- case ---
//~ ERROR R-Canon @11
canon Eq<Int> = EqInt;
fn main() -> Bool {
    let a = 1;
    with h = canon Eq<Int> { h.eq(&a, &a) }
}
//| trait Eq { fn eq(&self, o: &Self) -> Bool; }
//| impl Eq for Int {
//|     fn eq(&self, o: &Int) -> Bool with Alloc { Alloc.alloc(8); *self == *o }
//| }
