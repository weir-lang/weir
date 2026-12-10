// corpus.md §5.K.47 A-discard-raw-holding-in-unsafe ✅ R-Linear: inside `unsafe`, `discard` of a linear raw-holding struct is the `unsafe` code's to account for, though its type parameter may own glue (R-UnsafeScope clause 5)
// (kills `src/check/expr.rs:542:43: replace > with ==` and `… with <` in `Checker<'p>::check_expr_kind`) `eat` frees nothing: `B<P>`'s `x` owns no glue at run time. Value 3.
//~ OUTCOME value 3
struct P: forget { v: Int }
struct B<T>: linear { p: Ptr[heap] Int, x: T }
fn eat<T: forget>(b: B<T>) -> Unit {
    unsafe { discard b; }
}
fn main[al: Alloc, fr: Free]() -> Int {
    let p = alloc_raw<Int>[al](1usize);
    unsafe { eat<P>(B<P> { p: p, x: P { v: 3 } }); free_raw[fr](p, 1usize); };
    3
}
