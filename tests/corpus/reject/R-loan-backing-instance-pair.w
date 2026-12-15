// corpus.md §5.K.155 R-loan-backing-instance-pair ❌ R-HandOut, R-Loan: a callee, or a clause, holds a borrow of `p`'s state across a use of a capability supplied for another parameter, an instance whose clause allocates through its arena field over `Tr`, whose clauses enter `p`
// Decision 3352 (hole, found by review during the R-Loan × R-Owner × R-Unseen simplification attempt, decision 3350). A loan pair was checked against what the supplied instance and its Δ_inst enter, not the backings of the owners its state holds, which entering it runs (decision 708 keeps them out of Δ_inst). Receiver-loan monitor.
//~ ERROR R-HandOut @8
//~ ERROR R-Loan @22
//~ ERROR R-Loan @23
//~ UNCHECKED violation receiver-loan
effect Peek { tail op peek() -> &Int; }
handler P(mut n: Int) for Peek { tail peek() { &self.n } }
handler Tr[up: Alloc, p: Peek] for Alloc region up {
    tail alloc(l: Layout) { let r = p.peek(); up.alloc(l) }
    tail free(m: Mem[_]) { let r = p.peek(); up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
struct V: forget copy { x: Int }
effect Go { tail op go() -> Int; }
handler HA(a: Arena) for Go { tail go() { let r = alloc_ref(self.a, V { x: 5 }); r.x } finally { let a = self.a; destroy a } }
fn g[p: Peek, k: Go]() -> Int { let q = p.peek(); let m = k.go(); m +% *q }
effect Use { tail op u() -> Int; }
handler KU[p: Peek, k: Go] for Use { tail u() { let q = p.peek(); let m = k.go(); m +% *q } }
fn main[al: Alloc]() -> Int {
    with p = P(1) { with t = Tr[al, p] {
        let n1 = with h = HA(arena[t]()) { g[p, h]() };
        let n2 = with h = HA(arena[t]()) { with u = KU[p, h] { u.u() } };
        n1 +% n2
    } }
}
