// corpus.md §5.W.17 R-canon-terminates-gen-write-loop-beside ❌ R-Canon: a canonical clause writing a `Gen` node's field through a handle its `&Self` parameter holds still descends through that parameter's fields; only the handler beside it that recurses on its own argument is R-Canon (decision 3851)
//~ ERROR R-Canon @18
// `(*[pn] __self.g).hits = 1` writes the pool node `__self.g` names, outside what the shared borrow freezes, and leaves `__self` borrowing the same value: only an assignment or `&mut` of the name itself rebinds it (R-Canon clause 9; a write into the frozen value is W-Type). `&__self.k` is a field of `*__self`, so `EqK`'s cycle through every `Eq` handler descends and ends, and its declaration is not R-Canon; `LoopInt` hands `go` its own argument, so its is (clauses 6 and 9, through clause 3). Before, any write rooted at `__self` stopped clause 9 following it, and `EqK`'s declaration was R-Canon too. A reject case because a `Gen` dereference in a handler serving `K[_]` is outside the native slice (its pool is unknown there), which every accept case builds in. Unchecked, the run ends with value 1.
effect Eq<Self_> { fallible op eq(__self: &Self_, o: &Self_) -> Bool row { Panic } terminates; }
handler EqInt for Eq<Int> { fallible eq(__self: &Int, o: &Int) { *__self == *o } }
canon Eq<Int> = EqInt;
struct Node: forget copy { hits: Int }
struct K: forget copy { k: Int, g: Gen[home] Node }
handler EqK[pn: Panic] for Eq<K[_]> {
    fallible eq(__self: &K[_], o: &K[_]) {
        (*[pn] __self.g).hits = 1;
        with h = canon Eq<Int>[pn] { h.eq(&__self.k, &o.k) }
    }
}
canon Eq<K[_]> = EqK;
effect Loop<Self_> { tail op go(__self: &Self_) -> Int terminates; }
handler LoopInt for Loop<Int> { tail go(__self: &Int) { with h = canon Loop<Int> { h.go(__self) } } }
canon Loop<Int> = LoopInt;
fn main[al: Alloc, pn: Panic]() -> Int {
    let pl = pool[al]();
    let x = K { k: 1, g: gen_new(pl, Node { hits: 0 }) };
    let r = with h = canon Eq<K[pl]>[pn] { h.eq(&x, &x) };
    let n = (*[pn] x.g).hits;
    destroy pl;
    if r { n } else { 0 }
}
