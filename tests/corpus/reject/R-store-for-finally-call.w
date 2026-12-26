// corpus.md §5.K.155 R-store-for-finally-call ❌ R-Store: R-store-for-clause-call in `finally`
// A store an earlier iteration made in what `*self` reaches made the local pass for storage of `*self` at the head of the loop, where the last pass, the one that reports, judged it (R-Store clause 6, decision 16571).
//~ ERROR R-Store @9
//~ UNCHECKED violation borrow-liveness
struct Hd: forget { p: &Int }
effect G { tail op g() -> Unit; }
fn set(h: &mut Hd, x: &Int) -> Unit { h.p = x }
handler H(h: &mut Hd) for G { tail g() { () } finally { let b = 5; 
    for i in 0..2 { set(self.h, &b) } } }
fn main() -> Int { let z = 0; let d = Hd { p: &z }; with h = H(&mut d) { h.g() }; *d.p }
