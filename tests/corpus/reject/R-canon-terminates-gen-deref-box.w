// corpus.md §5.W.17 R-canon-terminates-gen-deref-box ❌ W-Cap, R-Canon: a capability-carrying dereference `*[pn] e` of a `Box` is W-Cap, and clause 9 does not follow it as the box's contents (decision 3850)
//~ ERROR W-Cap @13
//~ ERROR R-Canon @16
// `*[pn] __self.b` names a `Panic` capability, which only a `Gen` handle's dereference takes (W-Cap). Clause 9 follows a plain `*` of a `Box` alone, so `&(*[pn] __self.b).v` is no strict part, and `EqK`'s cycle through every `Eq` handler is R-Canon too (clauses 6 and 9, through clause 3). (kills `src/check/index.rs:2991:41: replace match guard caps.is_empty() with true in Places<'a>::place`)
effect Eq<Self_> { fallible op eq(__self: &Self_, o: &Self_) -> Bool row { Panic } terminates; }
handler EqInt for Eq<Int> { fallible eq(__self: &Int, o: &Int) { *__self == *o } }
canon Eq<Int> = EqInt;
struct V: forget copy { v: Int }
struct K: destruct { k: Int, b: Box[home] V }
handler EqK[pn: Panic] for Eq<K> {
    fallible eq(__self: &K, o: &K) {
        let w = &*__self;
        with h = canon Eq<Int>[pn] { h.eq(&(*[pn] __self.b).v, &o.k) }
    }
}
canon Eq<K> = EqK;
fn main[al: Alloc, fr: Free, pn: Panic]() -> Bool {
    let x = K { k: 1, b: new[al] V { v: 2 } };
    let r = with h = canon Eq<K>[pn] { h.eq(&x, &x) };
    destroy x;
    r
}
