// corpus.md §5.K.207 A-migrate-own-token-across-suspension ✅ R-Bound: a `pub fn` whose token `c` says `migrates` performs on `c` again after `c` suspended it, and owes no `portable` for `c` itself
// R-Migrate clause 6 leaves the token of the handler that moves the task to the caller. Value 2.
//~ OUTCOME value 2
effect C { once op sleep() -> Unit; tail op slept() -> Int; }
handler S(mut n: Int) for C { once sleep() cont k { self.n = self.n +% 1; resume k(()) } tail slept() { self.n } }
pub fn nap[c: C migrates]() -> Int { c.sleep(); c.sleep(); c.slept() }
fn main() -> Int { with h = S(0) { nap[h]() } }
