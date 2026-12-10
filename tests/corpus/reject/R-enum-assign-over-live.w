// corpus.md §5.T R-enum-assign-over-live ❌ W-ExplicitDrop
//~ ERROR W-ExplicitDrop @8
//~ UNCHECKED violation explicit-drop
struct G: destruct { n: Int } drop { event("g") }
enum E: destruct { Full(G), Empty }
fn main() -> Int {
    let e = Full(G { n: 1 });
    e = Empty;
    destroy e;
    0
}
