// corpus.md §5.K.207 R-loan-with-answer-owner-backing ❌ R-Loan: an arena that a `with` answers is destroyed while `w` borrows `x`, which the clause of its backing `h` writes
// What a `with` answers keeps the backing of the owner in it (R-Owner clause 9, decision 16625).
//~ ERROR R-Loan @18
//~ UNCHECKED violation frozen-referent
effect Z { tail op z() -> Unit; }
handler N for Z { tail z() { } }
handler Wr[up: Alloc](mut m: &mut Int) for Alloc region up {
    tail alloc(l: Layout) { up.alloc(l) }
    tail free(mm: Mem[_]) { *self.m = 5; up.free(mm) }
    tail resize(mm: &mut Mem[_], l: Layout) { up.resize(mm, l) }
}
fn f(a: Arena) -> Unit { destroy a }
fn main[al: Alloc]() -> Int {
    let x = 1;
    with h = Wr[al](&mut x) {
        let a = with n = N { let a = arena[h](); alloc_ref(a, 1); a };
        let w = &x;
        f(a);
        *w
    }
}
