// corpus.md §5.L.4 R-loan-value-holds-both ❌ R-Loan clause 32: one value holds `&mut w`, `w` an `&mut`, beside a borrow taken through `w`: `take` writes by the one what the other freezes
// Accepted before decision 16795: `both(&mut w, &*w)` met at the call, and the two in one argument met nowhere, as clause 21 leaves `&mut w` live at `&*w`. As a literal, bound first, in another struct, exclusive both, stored after, and returned.
//~ ERROR R-Loan @13
//~ ERROR R-Loan @14
//~ ERROR R-Loan @15
//~ ERROR R-Loan @16
//~ ERROR R-Loan @17
//~ ERROR R-Loan @18
//~ UNCHECKED violation frozen-referent
struct K: forget { z: &mut &mut Int, w: &Int }
struct J: forget { k: K, n: Int }
struct M: forget { z: &mut &mut Int, y: &mut Int }
fn literal(w: &mut Int) -> Int { take(K { z: &mut w, w: &*w }) }
fn bound(w: &mut Int) -> Int { let z = &mut w; let k = K { z: z, w: &*w }; take(k) }
fn nested(w: &mut Int) -> Int { let z = &mut w; let j = J { k: K { z: z, w: &*w }, n: 0 }; **j.k.z }
fn exclusive(w: &mut Int) -> Int { let z = &mut w; let m = M { z: z, y: &mut *w }; **m.z = 1; *m.y }
fn stored(w: &mut Int, c: &Int) -> Int { let k = K { z: &mut w, w: c }; k.w = &*w; **k.z }
fn returned(t: &mut &mut Int) -> K { K { z: &mut *t, w: &**t } }
fn take(k: K) -> Int { **k.z = 5; *k.w }
fn main() -> Int { let o = 41; literal(&mut o) }
