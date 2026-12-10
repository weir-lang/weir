// corpus.md §5.U R-return-skips-destroy ❌ W-ExplicitDrop
//~ ERROR W-ExplicitDrop @8
//~ UNCHECKED violation explicit-drop

// `return 0` leaves the function while needs-drop local `g` is still owned (W-ExplicitDrop).
struct G: destruct { n: Int } drop { event("drop") }
fn main() -> Int {
    let g = G { n: 1 };
    if true { return 0 } else { () };
    destroy g;
    1
}
