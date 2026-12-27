// corpus.md §5.D.1 R-loan-bare-destroy-enters-the-innermost-allocator ❌ R-Loan: a `destroy` that names no capability gives the box back by the innermost allocator in scope, whose `free` writes `n`
//~ ERROR R-Loan @11
//~ UNCHECKED violation frozen-referent
handler Count[up: Alloc](mut n: &mut Int) for Alloc region up {
    tail alloc(l: Layout) { up.alloc(l) }
    tail free(p: Mem[_]) { *self.n = 3; up.free(p) }
    tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) }
}
fn main[al: Alloc]() -> Int {
    let n = 0;
    with c = Count[al](&mut n) { let w = &n; let b = new[al] (5); destroy b; *w }
}
