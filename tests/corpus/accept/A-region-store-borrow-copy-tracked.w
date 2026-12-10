// corpus.md §5.K.7 A-region-store-borrow-copy-tracked ✅ R-borrow-store-region-ref's neighbour: a `forget` value borrowing a block's local is stored in a tracked arena, whose release reads nothing of it, in `main` and in a helper handed the arena
// Decision 3180 (mutation pass): releasing a value with no drop glue and no owner reads nothing it borrows, so the arena does not depend on `s` (no R-Escape at the block end) and a helper may store it into an owner it does not bind (no R-Store). Value 3.
//~ OUTCOME value 3
struct B: forget { r: &Int }
fn keep(t: &Tracked, x: &Int) -> Int { let p = alloc_ref(*t, B { r: x }); *p.r }
fn main[al: Alloc, fr: Free]() -> Int {
    let t = tracked_arena[al]();
    let n = { let s = 1; let p = alloc_ref(t, B { r: &s }); *p.r };
    let m = { let s = 2; keep(&t, &s) };
    destroy[fr] t;
    n +% m
}
