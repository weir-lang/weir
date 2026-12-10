// corpus.md §5.K.63 A-owner-param-alloc-before-loop ✅ R-Owner: `f` allocates through its owner parameter before a loop of several passes, and its caller enters the backing at the call
// What the code checked so far did with a node (`Ctx::marks`: backed, held, beside) is kept for the nodes declared before a loop when a pass is undone (`Ctx::undo_pass`, decision 727), so `f`'s summary says it enters the backing of `p` and `main` enters `al` at `f(&a)`, where the control-conformance oracle finds the backing's clause running for `main`'s activation (a mutant dropping those marks from the undo is unconformed here).
//~ OUTCOME value 1
struct P: forget copy { x: Int }
fn f(p: &Arena) -> Int {
    let q = alloc_ref(p, P { x: 1 });
    let i = 0usize;
    loop { if i < 2usize { i = add_proved(i, 1usize) } else { break } };
    (*q).x
}
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    f(&a)
}
