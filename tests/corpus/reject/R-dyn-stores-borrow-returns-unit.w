// corpus.md §5.K.48 R-dyn-stores-borrow-returns-unit ❌ R-Dyn: a `dyn` closure that stores a borrow through an `&mut` parameter is rejected though its result carries none
// (kills `src/check/dynbox.rs:145:29: replace || with && in Checker<'p>::check_dyn`) R-Dyn clause 4 rejects a box that stores a borrow (a summarised closure) whether or not its result carries one.
//~ ERROR R-Dyn @8
struct S: forget { r: &Int }
fn main[al: Alloc, fr: Free]() -> Int {
    let x = 1;
    let s = S { r: &x };
    let f = dyn[al] |p: &mut S, q: &Int| -> Unit { (*p).r = q };
    destroy f;
    *s.r
}
