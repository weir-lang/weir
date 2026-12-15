// corpus.md §5.K R-handout-state-lend-handle-target ❌ R-HandOut, R-Loan: a field not declared `mut` that holds a `Ref` handle is not plain through shared borrows: `bump` writes the handle's target through a copy of the handle, so `peek`'s `&self.h.v` is not exempt (R-HandOut clause 8, decision 12629's gate; review of round r14852)
// Without the second condition decision 12679's "fields not declared `mut`" would lend it; the receiver-loan monitor fires at `*q`. R-Loan refuses the loan held across `bump` too.
//~ ERROR R-HandOut @10
//~ ERROR R-Loan @18
//~ UNCHECKED violation receiver-loan
// --- shared setup ---
struct Node: forget copy { v: Int }
effect Rd { tail op peek() -> &Int; tail op bump() -> Unit; }
handler H(h: Ref[caller] Node) for Rd {
    tail peek() { &self.h.v }
    tail bump() { let y = self.h; y.v = y.v +% 1 }
}
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let r = alloc_ref(a, Node { v: 1 });
    with h = H(r) {
        let q = h.peek();
        h.bump();
        *q
    }
}
