// corpus.md §5.J A-escape-borrowing-box-alloc-ref-outlives ✅ R-Escape: a `dyn` box marked `&`, borrowing a block's local, stored by `alloc_ref` into a tracked arena that outlives the block (decisions 11381, 11385; value 7)
// Releasing a box reads none of its captures and runs no backing (R-Dyn clauses 2-3), so the arena does not depend on what the box borrows and outlives `x` (R-Escape at 0604ababd: "`t` holds a borrow of `x`"); the handle `b`, which does, dies in the block.
//~ OUTCOME value 7
fn main[al: Alloc, fr: Free]() -> Int {
    let t = tracked_arena[al]();
    let v = {
        let x = 5;
        let r = &x;
        let b = alloc_ref(t, dyn[al] & |y: Int| -> Int { y +% *r });
        7
    };
    destroy t;
    v
}
