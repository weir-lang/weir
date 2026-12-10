// corpus.md §5.K.68 A-shared-clause-hands-state-borrow-kernel ✅ R-Loan: a `shared` clause hands `&self.f` to an op across its S edge: a shared borrow under a `shared` receiver
// What code a scheduling point runs is handed is read off its type (`Checker::typed`): an `&Int` writes nothing, so other tasks entering the `shared` instance meet only readers. Weir had counted every handed value as exclusive there (decision 147), `KW.check` none (decision 746). `H`'s `f` is declared without `mut`, which no clause writes: as a `mut` field it is a cell no `shared` clause borrows since R-SharedState clause 8 (decisions 8061, 8062).
//~ OUTCOME value 1
effect E { linear op go(p: &Int) -> Int; }
handler H[d: E](f: Int) for E shared {
    linear go(p: &Int) cont k { resume k(d.go(&self.f)) }
}
handler L for E { linear go(p: &Int) cont k { resume k(*p) } }
fn main() -> Int { with l = L { with h = H[l](1) { let z = 2; h.go(&z) } } }
