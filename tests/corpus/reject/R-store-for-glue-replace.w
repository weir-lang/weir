// corpus.md §5.K.155 R-store-for-glue-replace ❌ R-Store: R-store-for-clause-call in drop glue, by `replace`
// A store an earlier iteration made in what `*self` reaches made the local pass for storage of `*self` at the head of the loop, where the last pass, the one that reports, judged it (R-Store clause 6, decision 16571).
//~ ERROR R-Store @8
//~ UNCHECKED violation borrow-liveness
struct Hd: forget { p: &Int, n: Int }
struct Dg: destruct { h: &mut Hd } drop {
    let b = 5;
    for i in 0..2 { let r = replace(&mut self.h.p, &b); }
}
fn main() -> Int { let z = 0; let d = Hd { p: &z, n: 1 }; { let q = Dg { h: &mut d }; destroy q }; *d.p }
