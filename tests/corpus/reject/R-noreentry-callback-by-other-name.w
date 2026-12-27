// corpus.md §5.K.207 R-noreentry-callback-by-other-name ❌ R-NoReentry: a callback parameter bound to another name enters, where a clause calls it, the instance it is handed to
// `z` is `j`, whose caller is told of what it may enter. (decision 16715).
//~ ERROR R-NoReentry @9
//~ UNCHECKED violation receiver-loan
effect P { tail op p(f: fn() -> Int) -> Int; tail op q() -> Int; }
handler HP(n: Int) for P { tail p(f: fn() -> Int) { f() } tail q() { self.n } }
fn give[q: P](j: fn[c: P any]() -> Int) -> Int { let z = j; z[q]() }
fn hand[q: P](g: fn() -> Int) -> Int { give[q](fn[c: P any] || -> Int { c.p(|| -> Int { g() }) }) }
fn main() -> Int { with a = HP(0) { hand[a](|| -> Int { a.q() }) } }
