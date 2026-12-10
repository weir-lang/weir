// corpus.md §5.K.196 A-mut-gate-canon-nested-chain-reversed ✅ R-Canon clause 10: a stateless trait's canonical handler whose nested trait capabilities chain `P` → `O` → `Q`, listed last link first, names the storage behind `Q`'s values its clause writes
// `Iter__Outer`'s `next` names `P` (its `__self`); `ia: Iter<P, O>` hands out `O`s, `ix: Iter<O, Q>` hands out `Q`s, and `ib.next(&mut q2)` writes behind a `Q`. Naming reaches `Q` only on a second pass over the capabilities, since `ix` comes before `ia`. Kills `src/check/reflect.rs:1446:36` `>` → `<` in `check_canon_conformance` (as of 84896eb4: one pass, R-Canon "writes the storage behind its `Q`'s values"). Value 18.
//~ OUTCOME value 18
// --- shared setup ---
effect Iter<Self_, T> { tail op next(__self: &mut Self_) -> Option<T> row {}; }
struct Count: forget { n: Int, max: Int }
handler Iter__Count for Iter<Count, Int> {
    tail next(__self: &mut Count) {
        if __self.n < __self.max { __self.n = __self.n +% 1; Some<Int>(__self.n) } else { None<Int>() }
    }
}
canon Iter<Count, Int> = Iter__Count;
struct Counts: forget { k: Int }
handler Iter__Counts for Iter<Counts, Count> {
    tail next(__self: &mut Counts) {
        __self.k = __self.k +% 1;
        Some<Count>(Count { n: __self.k, max: 9 })
    }
}
canon Iter<Counts, Count> = Iter__Counts;
struct Tens: forget { t: Int }
handler Iter__Tens for Iter<Tens, Counts> {
    tail next(__self: &mut Tens) {
        __self.t = __self.t +% 1;
        Some<Counts>(Counts { k: __self.t *% 2 })
    }
}
canon Iter<Tens, Counts> = Iter__Tens;
struct Outer<P>: forget { inner: P }
handler Iter__Outer<P: owned, O: forget owned, Q: forget owned>[ib: Iter<Q, Int>, ix: Iter<O, Q>, ia: Iter<P, O>] for Iter<Outer<P>, Int> {
    tail next(__self: &mut Outer<P>) {
        match ia.next(&mut __self.inner) {
            Some(o) => {
                let o2 = o;
                let got = match ix.next(&mut o2) {
                    Some(q) => { let q2 = q; let v = ib.next(&mut q2); destroy q2; v },
                    None => None<Int>(),
                };
                destroy o2;
                got
            },
            None => None<Int>(),
        }
    }
}
canon<P: owned canon(Iter<O>), O: forget owned canon(Iter<Q>), Q: forget owned canon(Iter<Int>)> Iter<Outer<P>, Int> = Iter__Outer<P, O, Q>;
fn main() -> Int {
    let o = Outer<Tens> { inner: Tens { t: 0 } };
    let s = 0;
    for k in 0..3 {
        match with h = canon Iter<Outer<Tens>, Int> { h.next(&mut o) } {
            Some(x) => { s = s +% x },
            None => (),
        }
    };
    s
}
