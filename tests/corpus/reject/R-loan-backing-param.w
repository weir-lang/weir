// corpus.md §5.K.155 R-loan-backing-param ❌ R-HandOut, R-Loan: a function holds a borrow of its capability parameter `p`'s state where the backing of an owner it was handed runs (it destroys the arena, allocates through it, destroys its `T`, hands it to a perform or to a callback); called with an arena over `Tr`, whose clauses enter `p`
// Decision 2961 (hole). The callee's summary said it enters the backing of its argument, not which loans it holds there, so the call never met `q` with `Tr`'s entry into `p`. Now the summary records `loan of p across the backing of x` (R-Loan clause 12) and the call checks it against the backings the argument brings. Receiver-loan monitor.
//~ ERROR R-HandOut @11
//~ ERROR R-Loan @27
//~ ERROR R-Loan @28
//~ ERROR R-Loan @30
//~ ERROR R-Loan @32
//~ ERROR R-Loan @34
//~ UNCHECKED violation receiver-loan
effect Peek { tail op peek() -> &Int; }
handler P(mut n: Int) for Peek { tail peek() { &self.n } }
handler Tr[up: Alloc, p: Peek] for Alloc region up {
    tail alloc(l: Layout) { let r = p.peek(); up.alloc(l) }
    tail free(m: Mem[_]) { let r = p.peek(); up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
effect Use { tail op u(x: Arena) -> Unit; }
handler DU for Use { tail u(x: Arena) { destroy x } }
fn drops[p: Peek](x: Arena) -> Int { let q = p.peek(); destroy x; *q }
fn allocs[p: Peek](x: Arena) -> Int { let q = p.peek(); with x { let b = rc[x.alloc](5); destroy b }; *q }
fn generic<T>[p: Peek](x: T) -> Int { let q = p.peek(); destroy x; *q }
fn performs[p: Peek, c: Use](x: Arena) -> Int { let q = p.peek(); c.u(x); *q }
fn calls[p: Peek](x: Arena, k: fn(Arena) -> Unit) -> Int { let q = p.peek(); k(x); *q }
fn main[al: Alloc]() -> Int {
    with p = P(1) { with t = Tr[al, p] {
        let a1 = arena[t](); with a1 { let b = rc[a1.alloc](5); destroy b };
        let n1 = drops[p](a1);
        let n2 = allocs[p](arena[t]());
        let a3 = arena[t](); with a3 { let b = rc[a3.alloc](5); destroy b };
        let n3 = generic<Arena>[p](a3);
        let a4 = arena[t](); with a4 { let b = rc[a4.alloc](5); destroy b };
        let n4 = with c = DU { performs[p, c](a4) };
        let a5 = arena[t](); with a5 { let b = rc[a5.alloc](5); destroy b };
        let n5 = calls[p](a5, |y: Arena| -> Unit { destroy y });
        n1 +% n2 +% n3 +% n4 +% n5
    } }
}
