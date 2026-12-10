// corpus.md §5.K.194 R-mut-chksimd-atomic-cell-freed-by-value ❌ R-Escape: `atomic_store(&b.c, …)` whose value operand destroys the box `b` the cell borrow points into; unchecked, the store writes a destroyed object (decision 3887)
// Decision 3887's audit: the atomic built-ins held nothing and checked no operand after the later ones ran; now the cell borrow and each value are held and checked as a call's arguments are.
//~ ERROR R-Escape @8
//~ UNCHECKED violation object-liveness
struct S: forget { c: Atomic[Int] }
fn main[al: Alloc]() -> Int {
    let b = new[al] S { c: atomic(1) };
    atomic_store(&b.c, { destroy b; 2 }, SeqCst);
    0
}
