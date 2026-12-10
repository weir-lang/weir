// corpus.md §5.S.2 R-frozen-reborrow-array-ref-after-write ❌ R-Loan: `w = array_ref(&*v, 0usize)` taken through `v = &h` after `**am = 22` wrote what `h`'s element `&mut` reaches, then `**w`; a reborrow is a read through its parent
// The write ends `v` (R-Loan, W-Type clause 15: a shared borrow of a holder freezes what its `&mut` reaches, decision 644), and `&*v` uses it. Unchecked, the element borrow is taken inside `v`'s frozen zone and keeps `v`'s stamp (`access_in`), so the read of `n` through it is frozen-referent; when it took a stamp of its own the run ended `value 22`, quiet (decision 9350, found by the stored-borrow hunt, decision 9292). The plain `&*v`, `match &*v` and argument forms are inside Kernel W, whose `zoneAccess` still stamps a reborrow fresh: parked in spikes/r9200-monreborrow/cases/ until the model mirrors it.
//~ ERROR R-Loan @11
//~ UNCHECKED violation frozen-referent
fn main() -> Int {
    let n = 1;
    let h: Array[1] &mut Int = [&mut n];
    let v = &h;
    let am = array_mut(&mut h, 0usize);
    **am = 22;
    let w = array_ref(&*v, 0usize);
    **w
}
