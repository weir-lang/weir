// corpus.md §5.W.17 R-reflect-lit-binder-names-value ❌ W-Name: a reflected literal's field binder spelled like a local of the same function

// The field binder `f` of `P { [f]: … }` names a type parameter in its expression, and `let f` a value of `main`: one name in two namespaces of a unit is W-Name (clause 5's namespaces), as a field loop's binder is. Static only.
// --- shared setup ---
struct P: forget copy { a: Int, b: Int }
// --- case ---
//~ ERROR W-Name @11
fn main() -> Int {
    let f = 1;
    if f == 1 { return f } else { () };
    let p = P { [f]: loop { } };
    p.a
}
