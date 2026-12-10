// corpus.md §5.L.1 R-recover-unknown-handler ❌ W-Name, W-ExplicitDrop

// `let x = with h = NoSuchHandler { 1 };` between two un-destroyed boxes: the unknown handler is one error and does not end the block, so both leaks are still reported.
//~ ERROR W-ExplicitDrop @10
//~ ERROR W-Name @11
//~ ERROR W-ExplicitDrop @12
//~ UNCHECKED ill-formed
struct Ast: forget { n: Int }
fn main[alloc: Alloc]() -> Unit {
    let b = new[alloc] Ast { n: 1 };
    let x = with h = NoSuchHandler { 1 };
    let c = new[alloc] Ast { n: 2 };
    ()
}
