// corpus.md §5.K.47 R-discard-raw-holding-outside-unsafe ❌ R-Linear: as A-discard-raw-holding-in-unsafe with the `discard` outside `unsafe`: only `unsafe` code answers for a raw-holding struct's glue
// (kills `src/check/expr.rs:542:43: replace > with >=` and `src/check/expr.rs:543:25: replace && with ||` in `Checker<'p>::check_expr_kind`) Static only: `B<P>` owns no glue at run time.
//~ ERROR R-Linear @7
struct P: forget { v: Int }
struct B<T>: linear { p: Ptr[heap] Int, x: T }
fn eat<T: forget>(b: B<T>) -> Unit {
    discard b;
}
fn main[al: Alloc, fr: Free]() -> Int {
    let p = alloc_raw<Int>[al](1usize);
    unsafe { eat<P>(B<P> { p: p, x: P { v: 3 } }); free_raw[fr](p, 1usize); };
    3
}
