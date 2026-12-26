// corpus.md §5.K.208 R-handout-of-mut-state-through-another-handler ❌ R-HandOut: `D`'s clause lends a field that it declares `mut`; `H`, which passes the borrow on, and the code that holds it across a callback are right in themselves
// Found by breaking the self-hosted check: with a mutant of `is_so` (nature.weir) it told otherwise, and no other case showed it.
//~ ERROR R-HandOut @7
//~ UNCHECKED outcome
effect Rd { once op peek() -> &Int; }
effect Ct { tail op tick() -> &Int; }
handler D(mut t: Int) for Ct { tail tick() { &self.t } }
handler H[d: Ct](n: Int) for Rd { tail peek() { d.tick() } }
fn f[e: Rd](g: fn() -> Unit) -> Int { let p = e.peek(); g(); *p }
fn main() -> Int { with d = D(0) { with h = H[d](7) { f[h](|| -> Unit {}) } } }
