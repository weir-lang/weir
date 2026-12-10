// corpus.md §5.J A-bound-supply-bounded-param-row-unnarrowed ✅ R-BoundSupply: a function within `soft` hands its `Alloc` parameter to a callee within `soft` too, and `main` supplies the root `Alloc` (decision 10901)
// Nothing stricter than `soft` narrows `mk`'s `a`: its row is `soft`'s, which the root's `{heap, block, halt}` meets. Value 1.
//~ OUTCOME value 1
struct Q: forget copy { x: Int }
limit soft = names only {Alloc, Free} ground {heap, block, halt};
fn rt[a: Alloc]() -> Unit within soft { let b = new[a] Q { x: 1 }; destroy[a] b }
fn mk[a: Alloc]() -> Unit within soft { rt[a]() }
fn main[al: Alloc]() -> Int {
    mk[al]();
    1
}
