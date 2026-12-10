// corpus.md §5.K.1 R-place-after-move ❌ W-Move Reading a field of a destroyed value is a use after move


//~ ERROR W-Move @10
//~ UNCHECKED violation object-liveness
struct Ast: forget { n: Int }
fn main[alloc: Alloc, fr: Free]() -> Int {
    let b = new[alloc] Ast { n: 1 };
    destroy b;
    b.n
}
//| destroy b;
//| b.n
