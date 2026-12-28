// corpus.md §5.D.1 A-loan-throw-after-a-store-of-what-was-written-before ✅ `*o` is written before the borrow of it is stored in `*q`, so the borrow is good past the abort
//~ OUTCOME value 3
handler Catch for Throw { raise throw(m: Str) { () } }
fn f[t: Throw](q: &mut &Int, o: &mut Int) -> Unit { *o = 3; *q = &*o; t.throw("x") }
fn main() -> Int { let z = 1; let r = &z; let n = 0; with c = Catch { f[c](&mut r, &mut n) }; *r }
