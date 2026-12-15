// corpus.md §5.K.155 R-loan-backing-mixed-owner ❌ R-HandOut, R-Bound, R-Loan: code holding a borrow of its capability `p`'s state destroys a value holding both an owner it was handed (a parameter, a clause's argument, glue's field) and one it made over its own `Alloc`; the handed arena is over `Tr`, whose clauses enter `p`
// Decision 3080 (hole). The value uses a capability in scope (the made arena's backing), so the handed arena's backing was taken to be in view and the loan of `p` across it went unrecorded. Now each owner the value reaches is judged: one reaching a handed referent is unseen whatever else is in view, so `mixed` records `loan of p across the backing of x` (R-Loan at the call), glue records it on `self` (R-Loan at `destroy[p, al] w`), and the clause reports it, blamed on the receiver (R-Bound at the `with`; the perform's own R-Loan, decision 2963, rejected that shape already). Receiver-loan monitor.
//~ ERROR R-HandOut @10
//~ ERROR R-Loan @27
//~ ERROR R-Bound @28
//~ ERROR R-Loan @28
//~ ERROR R-Loan @29
//~ UNCHECKED violation receiver-loan
effect Peek { tail op peek() -> &Int; }
handler P(mut n: Int) for Peek { tail peek() { &self.n } }
handler Tr[up: Alloc, p: Peek] for Alloc region up {
    tail alloc(l: Layout) { let r = p.peek(); up.alloc(l) }
    tail free(m: Mem[_]) { let r = p.peek(); up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
struct Two: forget { a: Arena, b: Arena }
effect Use { tail op u(x: Arena) -> Int; }
handler K[p: Peek, al: Alloc] for Use { tail u(x: Arena) { let q = p.peek(); let y = arena[al](); let s = Two { a: x, b: y }; destroy s; *q } }
struct WG: destruct { a: Arena } drop[p: Peek, al: Alloc] { let q = p.peek(); let y = arena[al](); let a = self.a; let s = Two { a: a, b: y }; destroy s; let n = *q; () }
fn mixed[p: Peek, al: Alloc](x: Arena) -> Int { let q = p.peek(); let y = arena[al](); let s = Two { a: x, b: y }; destroy s; *q }
fn main[al: Alloc]() -> Int {
    with p = P(1) { with t = Tr[al, p] {
        let a1 = arena[t](); with a1 { let b = rc[a1.alloc](5); destroy b };
        let a2 = arena[t](); with a2 { let b = rc[a2.alloc](5); destroy b };
        let a3 = arena[t](); with a3 { let b = rc[a3.alloc](5); destroy b };
        let w = WG { a: a3 };
        let n1 = mixed[p, al](a1);
        let n2 = with k = K[p, al] { k.u(a2) };
        destroy[p, al] w;
        n1 +% n2
    } }
}
