// corpus.md §5.D.1 R-loan-destroy-enters-an-allocator-of-a-reborrow ❌ R-Loan: the innermost allocator holds `&mut *e`, `w` is taken through `e` beside it, and the bare `destroy` enters the allocator, whose `free` writes there: a shared borrow of `e` ended the allocator's, which still says whose `&mut` it refined (decision 17139)
//~ ERROR R-Loan @12
//~ UNCHECKED violation frozen-referent
handler Count[up: Alloc](mut n: &mut Int) for Alloc region up {
    tail alloc(l: Layout) { up.alloc(l) }
    tail free(p: Mem[_]) { *self.n = 3; up.free(p) }
    tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) }
}
fn main[al: Alloc]() -> Int {
    let n = 0;
    let e = &mut n;
    with c = Count[al](&mut *e) { let w = &*e; let b = new[al] (5); destroy b; *w }
}
