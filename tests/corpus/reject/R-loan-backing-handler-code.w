// corpus.md §5.K.155 R-loan-backing-handler-code ❌ R-HandOut, R-Bound, R-Loan: handler code or glue holds a borrow of its capability `p`'s state where the backing of an owner it was handed runs: a clause allocating through its arena argument, a `finally` destroying an arena field, drop glue destroying its arena field, a `linear` clause destroying the `with`'s value `r`
// Decision 2962 (hole). A perform or a `with` hands handler code an owner without seeing what the code holds, so the code checks it where it runs: the loan is R-Loan blamed on the receiver, `p: shared` required. Drop glue records `loan of p across the backing of self`, which the destruction checks against the value it destroys (R-Loan at `destroy[p] w`). The perform also meets `k.u`'s hold on its Δ_inst (decision 2963). Receiver-loan monitor.
//~ ERROR R-HandOut @11
//~ ERROR R-Bound @32
//~ ERROR R-Loan @32
//~ ERROR R-Bound @34
//~ ERROR R-Loan @37
//~ ERROR R-Bound @38
//~ UNCHECKED violation receiver-loan
effect Peek { tail op peek() -> &Int; }
handler P(mut n: Int) for Peek { tail peek() { &self.n } }
handler Tr[up: Alloc, p: Peek] for Alloc region up {
    tail alloc(l: Layout) { let r = p.peek(); up.alloc(l) }
    tail free(m: Mem[_]) { let r = p.peek(); up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
effect Use { tail op u(x: Arena) -> Int; }
handler K[p: Peek] for Use { tail u(x: Arena) { let q = p.peek(); with x { let b = rc[x.alloc](5); destroy b }; *q } }
effect U { tail op u() -> Int; }
handler Hold[p: Peek](a: Arena) for U { tail u() { 1 } finally { let q = p.peek(); let a = self.a; destroy a; let n = *q; () } }
struct WG: destruct { a: Arena } drop[p: Peek] { let q = p.peek(); let a = self.a; destroy a; let n = *q; () }
effect Q { linear op a() -> Unit; }
handler Done[f: Fatal, al: Alloc, p: Peek] for Q { linear a() cont k {
    let r = resume k(());
    let q = p.peek();
    destroy r;
    let n = *q;
    f.fatal("done")
} }
fn main[f: Fatal, al: Alloc]() -> Int {
    with p = P(1) { with t = Tr[al, p] {
        let n1 = with k = K[p] { k.u(arena[t]()) };
        let a2 = arena[t](); with a2 { let b = rc[a2.alloc](5); destroy b };
        let n2 = with h = Hold[p](a2) { h.u() };
        let a4 = arena[t](); with a4 { let b = rc[a4.alloc](5); destroy b };
        let w = WG { a: a4 };
        destroy[p] w;
        let d = with h = Done[f, al, p] { h.a(); let a3 = arena[t](); with a3 { let b = rc[a3.alloc](5); destroy b }; a3 };
        destroy d;
        n1 +% n2
    } }
}
