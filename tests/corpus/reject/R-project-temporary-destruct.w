// corpus.md §5.L.16 R-project-temporary-destruct ❌ W-ExplicitDrop

// Projecting `v` out of a call result or a block value drops the rest of the destruct temporary, so its destructor never runs (explicit-drop monitor).
//~ ERROR W-ExplicitDrop @9
//~ UNCHECKED violation explicit-drop
struct D: destruct { v: Int } drop { event("drop") }
fn make() -> D { D { v: 1 } }
fn main() -> Int {
    make().v +% { D { v: 2 } }.v
}
//| make().v + { D { v: 2 } }.v   // D: destruct, drop { event("drop") }
