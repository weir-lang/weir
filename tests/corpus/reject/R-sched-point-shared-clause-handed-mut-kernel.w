// corpus.md §5.K.22 R-sched-point-shared-clause-handed-mut-kernel ❌ R-Loan, R-SharedState: a `shared` clause hands `&mut self.n` to a call that reaches a scheduling point: the argument lends the state to what the point lets run, as a live borrow does
// Decision 3603 (fragment seed 118000 reduced): `g0`'s call is a scheduling point with no S edge (`wait` installs `Now` and suspends on it), and its argument is an exclusive borrow of `self`'s state handed to the code the point runs (`own_entry`'s `handed`, `Met::Typed`), so under the `shared` receiver it conflicts (R-Loan clause 5, decision 2202). Before, `KW.check`'s `pointCheck` read only live borrows and `*self` stores and accepted it. Nothing else enters the instance here (unchecked: value 1).
//~ ERROR R-Loan @10
//~ ERROR R-SharedState @10
effect P { once op pause() -> Unit; }
handler Now for P { once pause() cont k { resume k(()) } }
fn wait() -> Unit { with w = Now { w.pause() } }
fn g0(a0: &mut Int) -> Unit { wait() }
effect Bump { tail op bump() -> Int; }
handler H(mut n: Int) for Bump shared { tail bump() { g0(&mut self.n); 1 } }
fn main() -> Int { with c = H(1) { c.bump() } }
