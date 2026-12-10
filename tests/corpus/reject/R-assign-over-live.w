// corpus.md §5.K.1 R-assign-over-live ❌ W-ExplicitDrop Assigning over an owned needs-drop value drops it implicitly


//~ ERROR W-ExplicitDrop @9
//~ UNCHECKED violation explicit-drop
struct Guard: destruct {} drop { event("drop:guard") }
fn main() -> Unit {
    let g = Guard {};
    g = Guard {};
    destroy g
}
//| let g = Guard {};
//| g = Guard {};
