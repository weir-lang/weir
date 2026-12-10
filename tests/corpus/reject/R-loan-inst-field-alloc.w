// corpus.md §5.S.2 R-loan-inst-field-alloc ❌ R-Loan: an allocation through an allocator whose state holds `&mut n` ends a shared loan of `n` live across it (hole 6580)
// `new[c] (5)` runs `Count`'s `alloc` clause, which writes `n` through `self.n`: an allocation writes no place itself (R-Loan clause 15), but the clauses it enters are code run there (R-Spawn clause 13), so `w`'s shared loan `&n` ends and `*w` is R-Loan. Unchecked, `*w` reads 1 under a borrow taken at 0 (frozen-referent).
//~ ERROR R-Loan @14
//~ UNCHECKED violation frozen-referent
handler Count[up: Alloc](mut n: &mut Int) for Alloc region up {
    tail alloc(l: Layout) { *self.n = *self.n +% 1; up.alloc(l) }
    tail free(p: Mem[_]) { up.free(p) }
    tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) }
}
fn main[al: Alloc]() -> Int {
    let n = 0;
    with c = Count[al](&mut n) {
        let w = &n;
        let b = new[c] (5);
        destroy b;
        *w
    }
}
