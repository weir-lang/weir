// corpus.md §5.W.17 A-canon-a-borrow-of-any-type-beside-a-view ✅ R-Canon: `canon<T> Eq<&T>` and `canon Eq<&Slice u8>` have no common instance, as no type parameter stands for an unsized type

// `&Slice u8` is no `&T`, `Slice u8` being no type argument (W-Type), so clause 1 finds no overlap and each borrow has one handler: `&Int` and `&&Int` the generic one, `&Slice u8` its own, `&&Slice u8` the generic one at `T = &Slice u8`, which opens the view's (decision 17705). `same` resolves each per instance.
// --- shared setup ---
effect Eq<Self_> { tail op eq(__self: &Self_, o: &Self_) -> Bool; }
handler EqInt for Eq<Int> { tail eq(__self: &Int, o: &Int) { event("int"); *__self == *o } }
canon Eq<Int> = EqInt;
handler EqRef<T: canon(Eq)> for Eq<&T> {
    tail eq(__self: &&T, o: &&T) { event("borrow"); with h = canon Eq<T> { h.eq(*__self, *o) } }
}
canon<T: canon(Eq)> Eq<&T> = EqRef<T>;
handler EqBytes for Eq<&Slice u8> {
    tail eq(__self: &&Slice u8, o: &&Slice u8) { event("view"); (*__self).len == (*o).len }
}
canon Eq<&Slice u8> = EqBytes;
fn same<T: canon(Eq)>(a: &T, b: &T) -> Bool { with h = canon Eq<T> { h.eq(a, b) } }
// --- case ---
//~ OUTCOME value false
//~ TRACE borrow, int, borrow, borrow, int, view, borrow, view
fn main() -> Bool {
    let i = 1;
    let r = &i;
    let rr = &r;
    let b = b"ab";
    let c = b"abc";
    let vb = &b;
    let vc = &c;
    with h = canon Eq<&Int> { h.eq(&r, &r) };
    same<&&Int>(&rr, &rr);
    with h = canon Eq<&Slice u8> { h.eq(&b, &b) };
    same<&&Slice u8>(&vb, &vc)
}
