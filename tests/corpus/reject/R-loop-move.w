// corpus.md §5.K.1 R-loop-move ❌ W-Move A value that is declared outside a loop and moved inside it is used again on the next iteration


//~ ERROR W-Move @9
//~ UNCHECKED violation object-liveness
struct Ast: forget { n: Int }
fn main[alloc: Alloc, fr: Free]() -> Unit {
    let b = new[alloc] Ast { n: 1 };
    loop { destroy b }
}
//| let b = new[alloc] Ast { n: 1 };
//| loop { destroy b }
