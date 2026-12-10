// corpus.md §5.P.3 A-bound-raise-no-migration ✅ `fn twice[t: Throw, p: Panic](n: Int) -> Int { let x = two[t](n); if x > 100 { p.panic("big") } else { x } }` holds the exclusive `p` across `two[t](n)`, supplied `Catch`, a `Throw` handler declared `strict`

// A `raise` op never resumes its performer, so `t`'s default bound does not migrate. Value 0, trace `neg`. `twice` holds the exclusive `p` across `two[t](n)`: a `raise` op never resumes its performer, so `t` does not migrate it under the default bound, and `Catch`, declared `strict`, satisfies it (decision 139).
//~ OUTCOME value 0
//~ TRACE neg
handler Catch for Throw strict { raise throw(m: Str) { event(m); 0 } }
fn two[t: Throw](n: Int) -> Int { if n < 0 { t.throw("neg") } else { n } }
fn twice[t: Throw, p: Panic](n: Int) -> Int { let x = two[t](n); if x > 100 { p.panic("big") } else { x } }
fn main[p: Panic]() -> Int { with t = Catch { twice[t, p](0 -% 1) } }
