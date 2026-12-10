// corpus.md §5.S.2 R-frozen-state-excl-finally-own-field ❌ R-Loan: R-frozen-state-shared-finally-own-field under an exclusive receiver
// A `finally` of an exclusive handler takes a fresh borrow of its state that freezes the state's own storage (`Fresh::Own`, decision 7842): only a `shared` instance's makes it `Fresh::Yes` (`Access::fin`), so the write of `self.x` under `p` is seen at the read.
//~ ERROR R-Loan @8
//~ UNCHECKED violation frozen-referent
effect E { tail op go() -> Int; }
handler H(mut x: Int) for E {
    tail go() { self.x }
    finally { let p = &self.x; self.x = 5; if *p == 5 { event("five") } else { event("one") } }
}
fn main() -> Int { with h = H(1) { h.go() } }
