// corpus.md §5.S.4 A-loan-behind-in-loop-held-outer ✅ value 0: a `loop` body re-points `rb`, declared before it, at `&*b`, the payload of an `Rc` that holds an `&mut`; `rb` is read after the loop (decision 7338)
// `&*b` lends storage past a handle, so it also takes the shared loan of what the payload's `&mut` points to (`behind_loan`, R-Loan clause 17), a loan node of its own (`LoanAt::Behind`). `loan_nodes` makes that node before the loop, as it does the borrow's own, so the back edge carries it: made in the iteration, `rb` would hold a node of the iteration (R-Escape: "`rb` holds a borrow of `&*b`, which ends with this loop iteration").
//~ OUTCOME value 0
struct S2: forget { r: &mut Int }
fn main[al: Alloc]() -> Int {
    let n = 0;
    let b = rc[al](S2 { r: &mut n });
    let rb = &*b;
    let j = 0u32;
    loop { if j < 2u32 { rb = &*b; j = add_proved(j, 1u32) } else { break } };
    let u = *(*rb).r;
    destroy b;
    u
}
