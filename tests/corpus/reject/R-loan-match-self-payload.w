// corpus.md §5.T R-loan-match-self-payload ❌ R-Loan
//~ ERROR R-Loan @9
//~ UNCHECKED violation receiver-loan
enum Opt: forget { Full(Int), Empty }
effect E { once op step() -> Unit; tail op bump() -> Unit; }
handler H[al: Alloc](mut slot: Opt) for E {
    once step() cont k {
        match &mut self.slot {
            Full(x) => { let r = resume k(()); *x = 1; r },
            Empty => resume k(()),
        }
    }
    tail bump() { self.slot = Empty }
}
fn main[al: Alloc]() -> Int {
    with h = H[al](Full(0)) {
        h.step();
        h.bump();
        0
    }
}
