// corpus.md §5.L.4 R-loan-value-slot-and-borrow ❌ R-Loan clause 32 × R-Store clause 18: one argument brings a slot and the borrow a callee stores there, so the caller's slot gains it
// By the callee itself, one it hands on to, a getter's result, a callback, an op and a lock's body: each makes `s` hold `w` beside a borrow through it, or leaves `p` borrowing what is written next. Accepted before decision 16896.
//~ ERROR R-Loan @18
//~ ERROR R-Loan @19
//~ ERROR R-Loan @20
//~ ERROR R-Loan @21
//~ ERROR R-Loan @22
//~ ERROR R-Loan @26
//~ UNCHECKED violation frozen-referent
struct F: forget { a: &mut &Int, b: &Int }
struct S: forget { p: &Int, w: &mut Int }
effect Put { tail op put(f: F) -> Unit; }
handler Now for Put { tail put(f: F) { *f.a = f.b } }
fn fill(f: F) -> Unit { *f.a = f.b }
fn deep(f: F) -> Unit { fill(f) }
fn get(w: & &mut Int) -> &Int { &**w }
fn both(s: &mut S) -> Int { *s.w = 5; *s.p }
fn pair(s: &mut S) -> Int { fill(F { a: &mut s.p, b: &*s.w }); both(&mut *s) }
fn handed(s: &mut S) -> Int { deep(F { a: &mut s.p, b: &*s.w }); both(&mut *s) }
fn getter(s: &mut S) -> Int { fill(F { a: &mut s.p, b: get(&s.w) }); both(&mut *s) }
fn called(s: &mut S, g: fn(F) -> Unit) -> Int { g(F { a: &mut s.p, b: &*s.w }); both(&mut *s) }
fn op[c: Put](s: &mut S) -> Int { c.put(F { a: &mut s.p, b: &*s.w }); both(&mut *s) }
fn lock[l: Lock]() -> Int {
    let x = 1; let z = 0; let p = &z;
    { let m = mutex(F { a: &mut p, b: &x }); l.with_lock(&m, |f: &mut F| -> Unit { *f.a = f.b }) };
    x = 9; *p
}
fn main() -> Int { let o = 41; let z = 0; let s = S { p: &z, w: &mut o }; pair(&mut s) }
