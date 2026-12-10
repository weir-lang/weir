// corpus.md §5.M.2 R-closure-move-captured ❌ W-Move

// A closure captures `p` by reference; moving it out of the closure would leave the outer `p` dangling (object-liveness monitor).
//~ ERROR W-Move @10
//~ ERROR W-Move @12
//~ UNCHECKED violation object-liveness
struct Tx: linear {}
fn main() -> Unit {
    let p = Tx {};
    let c = || -> Unit { let q = p; discard q };
    c();
    discard p
}
