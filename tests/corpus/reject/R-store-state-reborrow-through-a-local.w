// corpus.md §5.K R-store-state-reborrow-through-a-local ❌ R-Store: a clause reborrows what a field of its state points to, by a local that borrows the state, and stores that in the state, which outlives the clause
//~ ERROR R-Store @6
//~ UNCHECKED violation receiver-loan
struct S: forget { w: &mut Int }
effect Go { tail op go() -> Unit; }
handler H(mut s: S) for Go { tail go() { let v = &mut self.s; v.w = &mut *v.w } }
fn main() -> Int { let n = 1; with h = H(S { w: &mut n }) { h.go(); h.go() }; n }
