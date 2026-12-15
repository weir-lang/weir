// corpus.md §5.S.2 R-state-lend-finally-writes-under-result ❌ R-HandOut, R-Escape: `peek` lends `&*self.h` over state `h: &mut Int`, the result leaves the `with`, and `finally` writes `*self.h = 5` under it
// Found by review (HDHunt h2, round r7600). Before decision 7805 the clause's `&*self.h` took what the field borrows alone (`n`), so the `with`'s value outlived the instance with nothing tying it to the state, and `*p` read `n` after `finally` wrote it. Under a reborrow through an `&mut` takes the path it was reached by (R-Loan clause 3, design decision 84), `&*self.h` borrows the state and the op's declaration admits it (`state_places` walks `&mut`): the `with`'s value borrows the instance's state past its end. Frozen-referent sees the write at `*p`.
//~ ERROR R-HandOut @7
//~ ERROR R-Escape @8
//~ UNCHECKED violation frozen-referent
effect Pk { tail op peek() -> &Int; }
handler HP(mut h: &mut Int) for Pk { tail peek() { &*self.h } finally { *self.h = 5 } }
fn main() -> Int { let n = 0; let p = with c = HP(&mut n) { c.peek() }; *p }
