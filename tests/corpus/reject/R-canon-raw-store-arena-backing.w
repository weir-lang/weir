// corpus.md §5.W.17 R-canon-raw-store-arena-backing ❌ R-Canon: an arena made in a canonical clause draws from the installation's `Alloc`, whose `alloc` is `fallible` as the trait row declares it, and an owner's backing `alloc` is `tail` (R-Owner, decision 637); was A-canon-raw-store-forget
//~ ERROR R-Canon @16
// R-canon-raw-store-undeclared at `P: forget`: the raw store counts as a destroy of `T` (R-TypeBound clause 10), and destroying `P` needs nothing outside the trait row, so the declaration checks; the slot left in the released arena holds nothing to destroy (decision 618).
effect Keep<Self_> { fallible op keep(x: Self_) -> Int row { Alloc }; }
handler KeepAny<T>[al: Alloc] for Keep<T> {
    fallible keep(x: T) {
        let a = arena[al]();
        with a {
            let p = alloc_raw<T>[a.alloc](1usize);
            unsafe { ptr_write(p, x) };
        };
        destroy a;
        1
    }
}
canon Keep<P> = KeepAny<P>;
struct P: forget { n: Int }
fn main[al: Alloc]() -> Int {
    with h = canon Keep<P>[al] { h.keep(P { n: 7 }) }
}
