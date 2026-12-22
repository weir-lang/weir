// corpus.md §5.K.80 A-new-linear-shared-borrow-held ✅ R-Loan: `new[t]` allocates for a linear value holding a shared borrow of `shared` handler `p`'s state while `t`'s `alloc` clause reads `p`: the value stays pending, a shared borrower, and a shared entry does not conflict with it (trace `alloc, eat`)
// Kills `src/check/expr.rs:1371:30: replace < with > in Checker<'p>::check_allocation` and `replace < with == …`. `L` is linear, so `own_operand` holds it pending (`mark` below the pending length): R-Loan sees it as a typed borrower, not exclusive, which `p`'s `shared` mode admits. With either mutant its origins were also handed to `entry_check` as an untyped, exclusive argument, and the allocation was R-Loan. The throw's guard moves the value out of its box to `L`'s canonical consumer.
//~ OUTCOME unwind "x"
//~ TRACE alloc, eat
effect Peek { tail op peek() -> &Int; }
handler P(n: Int) for Peek shared { tail peek() { &self.n } }
handler Tr[up: Alloc, p: Peek] for Alloc region up {
    tail alloc(l: Layout) { let r = p.peek(); let n = *r; event("alloc"); up.alloc(l) }
    tail free(m: Mem[_]) { up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
#[on_abort = eat]
struct L: linear { r: &Int }
fn eat(l: L) -> Unit { event("eat"); discard l }
fn main[al: Alloc, th: Throw]() -> Unit {
    with p = P(1) { with t = Tr[al, p] {
        let b = new[t] L { r: p.peek() };
        th.throw("x") on_abort { let v = unbox[t](b); eat(v) };
        ()
    } }
}
