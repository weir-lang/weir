// corpus.md §5.S.2 A-frozen-dyn-call-replaced-before-borrow ✅ value 9: R-frozen-dyn-call-through-borrow with the borrow taken after `replace`; a call through it meets no write after its stamp
// `r = &d` is taken after the `replace`, so the walk of `r` at the call (`dyn_closure`, decision 7102) sees nothing written since; the call runs the new closure.
//~ OUTCOME value 9
fn main[al: Alloc, fr: Free]() -> Int {
    let d = dyn[al] || -> Int { 3 };
    let old = replace(&mut d, dyn[al] || -> Int { 9 });
    destroy[fr] old;
    let r = &d;
    let n = r();
    destroy[fr] d;
    n
}
