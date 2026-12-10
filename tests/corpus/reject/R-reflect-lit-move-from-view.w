// corpus.md §5.W.17 R-reflect-lit-move-from-view ❌ W-Move

// `[v] { [f]: p.[f] }` in a derived `Clone` reads a payload field by value through the shared view `p`: the field binder's type is abstract, so the read moves a field out of a borrow (W-Move clause 1); R-reflect-abstract-not-copy's literal twin. Static only.
// --- shared setup ---
effect Clone<Self_> { tail op clone(__self: &Self_) -> Self_; }
// --- case ---
//~ ERROR W-Move @9
fn clone_of<T: reflect(Clone)>(x: &T) -> T {
    comptime match &*x { [v](p) => [v] { [f]: p.[f] } }
}
fn main() -> Int { 0 }
