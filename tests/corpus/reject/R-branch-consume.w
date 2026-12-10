// corpus.md §5.K.1 R-branch-consume ❌ W-ExplicitDrop A needs-drop value that is destroyed on only one branch leaks on the other


//~ ERROR W-ExplicitDrop @9
//~ UNCHECKED violation explicit-drop
struct Guard: destruct {} drop { event("drop:guard") }
fn main() -> Unit {
    let g = Guard {};
    if 1 == 2 { destroy g } else { () }
}
//| let g = Guard {};
//| if 1 == 2 { destroy g } else { () }
