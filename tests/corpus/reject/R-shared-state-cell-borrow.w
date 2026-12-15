// corpus.md §5.R.4 R-shared-state-cell-borrow ❌ R-SharedState, R-HandOut: a `shared` clause lends `&self.n` of its `mut` field after writing it; handed beside an arena whose backing enters the instance, native code took the borrow for frozen (`noalias readonly`)
// Decision 8060's hole (mutant 46744 of `WEIR_MUT_SEED=1`, A-loan-backing-handed-borrow-ended with `self.n = 5` inserted into `peek`), reduced. `read` hands `p.peek()`, a shared borrow of `p`'s state, to `get` beside `x`, whose backing `Tr[al, p]` runs `p.peek()` when `x` is released: R-Loan's mode rule (clause 4) took a shared borrow of a `shared` instance's state as frozen against its shared uses, but every clause of the instance writes its `mut` fields in place, and `get`'s `&Int` parameter is `noalias readonly` natively. Unchecked, the noalias monitor fires in `get`; natively a variant reading `*q` before and after `destroy x` printed 203 at `-O0` and 202 at `-O` (spikes/r7820-shared-state/). R-SharedState clause 8 (design decision 87; decisions 8061, 8065): a `shared` clause reads a `mut` field by copy and writes it by assignment or `replace`, so the borrow is refused at `&self.n` whatever writes it; lending a field declared without `mut` is accepted (A-loan-backing-handed-borrow-ended).
//~ ERROR R-HandOut @7
//~ ERROR R-SharedState @7
//~ UNCHECKED violation noalias
effect Pk { tail op peek() -> &Int; }
handler P(mut n: Int) for Pk shared { tail peek() { self.n = 5; &self.n } }
handler Tr[up: Alloc, p: Pk] for Alloc region up {
    tail alloc(l: Layout) { up.alloc(l) }
    tail free(m: Mem[_]) { let r = p.peek(); up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
fn get(q: &Int, x: Arena) -> Int { *q }
fn read[p: Pk](x: Arena) -> Int { get(p.peek(), x) }
fn main[al: Alloc]() -> Int {
    with p = P(1) { with t = Tr[al, p] {
        let a = arena[t](); with a { let b = rc[a.alloc](5); destroy b };
        read[p](a)
    } }
}
