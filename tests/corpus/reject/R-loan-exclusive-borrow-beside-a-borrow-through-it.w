// corpus.md §5.K.208 R-loan-exclusive-borrow-beside-a-borrow-through-it ❌ R-Loan: a struct that holds `&mut *t` beside `&**t`: told where it is made, where the pair is stored field by field, and where its two fields are handed on
// Found by breaking the self-hosted check: with a mutant of `Lending::passed` (excl.weir) it told otherwise, and no case of a bounded pass showed it.
//~ ERROR R-Loan @9
//~ ERROR R-Loan @10
//~ ERROR R-Loan @11
//~ UNCHECKED violation frozen-referent
struct K: forget { z: &mut &mut Int, w: &Int }
fn use2(z: &mut &mut Int, w: &Int) -> Int { **z = 5; *w }
fn tk(k: K) -> Int { use2(k.z, k.w) }
fn ret(t: &mut &mut Int) -> K { K { z: &mut *t, w: &**t } }
fn sto(k: &mut K, t: &mut &mut Int) -> Unit { k.z = &mut *t; k.w = &**t; }
fn main() -> Int { let c0 = false; let o = 41; let q = 7; let q2 = 8; let q3 = 9; let res = { let w = &mut o; tk(ret(&mut w)) }; res }
