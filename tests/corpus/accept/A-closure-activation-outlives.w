// corpus.md §5.K.33 A-closure-activation-outlives ✅ R-Owner: a closure made inside `with s { … }` keeps the activation when called after it ends
// (bug: the interpreter also counted dynamic activations and fired ambient at the closure's `alloc`, though activation is lexical, decision 106) `f` is made inside `with s`, so its `s.alloc` is active wherever it is called; the region is still live (value 1).
//~ OUTCOME value 1
struct P: forget { x: Int }
fn main[al: Alloc]() -> Int {
    let s = arena[al]();
    let f = with s { |n: Int| -> Int { let b = new[s.alloc] P { x: n }; let v = b.x; destroy b; v } };
    f(1)
}
