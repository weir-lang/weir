// corpus.md §5.K.155 R-loan-backing-carried-instance ❌ R-HandOut, R-Loan: an instance carries an arena its code was handed (over `Tr`, whose clauses enter `p`): the arena's region capability given to a callee holding a borrow of `p` across its use, installed in a handler's Δ_inst entered later under a borrow, or beside `p` in one whose clause holds such a borrow across its use; or the arena as a handler's field its clause allocates through
// Decision 3351 (hole, found by review during the R-Loan × R-Owner × R-Unseen simplification attempt, decision 3350). The region capability of a handed owner, and an instance holding one, carried only the backings in view (`CapInfo::backs`), so a callee's or a clause's loan pair and every later entry of the instance missed the backing the owner's caller supplies. The stand-in for it is now among those backings. Receiver-loan monitor.
//~ ERROR R-HandOut @10
//~ ERROR R-Loan @28
//~ ERROR R-Loan @29
//~ ERROR R-Loan @30
//~ ERROR R-Loan @31
//~ UNCHECKED violation receiver-loan
effect Peek { tail op peek() -> &Int; }
handler P(mut n: Int) for Peek { tail peek() { &self.n } }
handler Tr[up: Alloc, p: Peek] for Alloc region up {
    tail alloc(l: Layout) { let r = p.peek(); up.alloc(l) }
    tail free(m: Mem[_]) { let r = p.peek(); up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
struct V: forget copy { x: Int }
effect Use { tail op u() -> Int; }
handler KA[a: Alloc] for Use { tail u() { let b = rc[a](5); let v = *b; destroy b; v } }
handler KAP[a: Alloc, p: Peek] for Use { tail u() { let q = p.peek(); let b = rc[a](5); let v = *b; destroy b; v +% *q } }
handler HA(a: Arena) for Use { tail u() { let r = alloc_ref(self.a, V { x: 5 }); r.x } finally { let a = self.a; destroy a } }
fn g[p: Peek, a: Alloc]() -> Int { let q = p.peek(); let b = rc[a](5); let v = *b; destroy b; v +% *q }
fn region_callee[p: Peek](x: Arena) -> Int { let n = with x { g[p, x.alloc]() }; destroy x; n }
fn region_inst[p: Peek](x: Arena) -> Int { let n = with x { with k = KA[x.alloc] { let q = p.peek(); let m = k.u(); m +% *q } }; destroy x; n }
fn region_clause[p: Peek](x: Arena) -> Int { let n = with x { with k = KAP[x.alloc, p] { k.u() } }; destroy x; n }
fn field[p: Peek](x: Arena) -> Int { with k = HA(x) { let q = p.peek(); let m = k.u(); m +% *q } }
fn main[al: Alloc]() -> Int {
    with p = P(1) { with t = Tr[al, p] {
        let n1 = region_callee[p](arena[t]());
        let n2 = region_inst[p](arena[t]());
        let n3 = region_clause[p](arena[t]());
        let n4 = field[p](arena[t]());
        n1 +% n2 +% n3 +% n4
    } }
}
