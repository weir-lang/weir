// corpus.md §5.K.80 R-new-value-borrows-alloc-reach ❌ R-HandOut, R-Loan: `new[t]` allocates for a value borrowing `p`'s state, and `t`'s `alloc` clause bumps `p`: the allocation owns its non-linear operand, whose origins it hands to the entry check, so entering `t` (and `p` in its Δ_inst) while the borrow is held is R-Loan
// Kills `src/check/expr.rs:1371:30: replace < with <= in Checker<'p>::check_allocation` and `replace < with == …`. `W` is not linear, so `own_operand` holds nothing and `mark` is the pending length: the value is not pending and no local holds it yet, and only `handed` carries its origins to `entry_check`. With either mutant `handed` is empty and the program is accepted. Unchecked, `p.peek()`'s borrow is made before `alloc` runs `p.bump()`, then read through `b` (receiver-loan monitor).
//~ ERROR R-HandOut @7
//~ ERROR R-Loan @16
//~ UNCHECKED violation receiver-loan
effect Peek { tail op peek() -> &Int; tail op bump() -> Unit; }
handler P(mut n: Int) for Peek { tail peek() { &self.n } tail bump() { self.n = self.n +% 1 } }
handler Tr[up: Alloc, p: Peek] for Alloc region up {
    tail alloc(l: Layout) { p.bump(); up.alloc(l) }
    tail free(m: Mem[_]) { up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
struct W: forget { r: &Int }
fn main[al: Alloc, fr: Free]() -> Int {
    with p = P(1) {
        let b = with t = Tr[al, p] { new[t] W { r: p.peek() } };
        let v = *(*b).r;
        destroy b;
        v
    }
}
