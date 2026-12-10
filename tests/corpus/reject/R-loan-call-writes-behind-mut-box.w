// corpus.md §5.S.2 R-loan-call-writes-behind-mut-box ❌ R-Loan: as R-loan-call-writes-behind-mut, the callee replacing the box through the `&mut` it copies out of its argument's referent, under a shared borrow into that box (decisions 5375, 5376)
// `swap_in` replaces `**r` through the copy `*r`; the old box is destroyed while `w` still borrows its contents. Before decision 5376 that copy, handed to `replace`, left `swap_in`'s footprint for `r` empty (R-Footprint clause 2 says everything); before decision 5375 even everything ended no loan of `x`, which only `m`'s `&mut` lends.
//~ ERROR R-Loan @10
//~ UNCHECKED violation object-liveness
fn swap_in(r: &mut &mut Box[_] Int, b: Box[_] Int) -> Box[_] Int { replace(*r, b) }
fn main[a: Alloc, f: Free]() -> Int {
    let x = new[a] (1);
    let m = &mut x;
    let w = &*x;
    let old = swap_in(&mut m, new[a] (5));
    destroy[f] old;
    let t = *w;
    destroy[f] x;
    t
}
