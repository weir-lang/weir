// corpus.md §5.K.155 R-store-for-clause-call ❌ R-Store: a clause stores a borrow of its local in what a field points to, by a call in a `for`
// A store an earlier iteration made in what `*self` reaches made the local pass for storage of `*self` at the head of the loop, where the last pass, the one that reports, judged it (R-Store clause 6, decision 16571).
//~ ERROR R-Store @9
//~ UNCHECKED violation borrow-liveness
struct Hd: forget { p: &Int }
effect G { tail op g() -> Unit; }
fn set(h: &mut Hd, x: &Int) -> Unit { h.p = x }
handler H(h: &mut Hd) for G { tail g() { let b = 5; 
    for i in 0..2 { set(self.h, &b) } } }
fn main() -> Int { let z = 0; let d = Hd { p: &z }; with h = H(&mut d) { h.g() }; *d.p }
