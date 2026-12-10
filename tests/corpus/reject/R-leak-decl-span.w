// corpus.md §5.L.3 R-leak-decl-span ❌ W-ExplicitDrop

// Each leaked box is reported at its `let`, with a note at its scope. Each leaked box is reported where it is bound, with a note at the end of its scope.
//~ ERROR W-ExplicitDrop @8
//~ ERROR W-ExplicitDrop @10
struct Ast: forget { n: Int }
fn main[alloc: Alloc]() -> Unit {
    let b = new[alloc] Ast { n: 1 };
    let x = 1;
    let c = new[alloc] Ast { n: 2 };
    ()
}
