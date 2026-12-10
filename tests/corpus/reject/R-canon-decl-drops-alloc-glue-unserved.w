// corpus.md §5.W.17 R-canon-decl-drops-alloc-glue-unserved ❌ R-DropRow: A-canon-decl-drops-alloc's declaration installed at `Hold<G>`, whose glue takes an `Lg`, which the `Free` the handler's `drops {al}` takes from the installation's `Alloc` does not supply (decision 10105)
// The declaration's parameter is held where it resolves (R-Canon clause 11): the installation's pool is the handler's bound, and `G`'s glue needs `Lg`. Accepting the declaration leaves this check in place.
//~ ERROR R-DropRow @16
//~ UNCHECKED violation ambient
effect Lg { tail op lg(n: Int) -> Unit; }
handler LgF for Lg shared { tail lg(n: Int) { () } }
effect Keep<Self_> { fallible op keep(x: Self_, y: Self_) -> Self_ row {Alloc}; }
struct Hold<T>: destruct { v: T }
struct G: destruct { n: Int } drop[l: Lg] { l.lg(self.n) }
handler KeepFirst<T: drops {al}>[al: Alloc] for Keep<Hold<T>> {
    fallible keep(x: Hold<T>, y: Hold<T>) { destroy y; x }
}
canon<T: drops {Alloc}> Keep<Hold<T>> = KeepFirst<T>;
fn main[al: Alloc]() -> Int {
    with l = LgF {
        let k = with h = canon Keep<Hold<G>>[al] { h.keep(Hold<G> { v: G { n: 1 } }, Hold<G> { v: G { n: 2 } }) };
        let x = k.v.n;
        destroy k;
        x
    }
}
