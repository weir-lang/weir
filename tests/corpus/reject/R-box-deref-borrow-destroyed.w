// corpus.md §5.T R-box-deref-borrow-destroyed ❌ R-Escape

// A payload borrow taken through `&*b` depends on `b`, whose box holds the variant: once `destroy b` frees it, reading `*n` reads freed storage (object-liveness monitor) (decision 451).
//~ ERROR R-Escape @12
//~ UNCHECKED violation object-liveness
enum E: destruct { V(Int), W }
fn main[alloc: Alloc, fr: Free]() -> Int {
    let zero = 0;
    let b = new[alloc] V(7);
    let n = match &*b { V(x) => x, W => &zero };
    destroy b;
    *n
}
//| let b = new V(7); let n = match &*b { V(x) => x, W => &zero }; destroy b; *n
