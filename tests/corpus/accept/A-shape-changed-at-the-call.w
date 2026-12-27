// corpus.md §5.K.208 A-shape-changed-at-the-call ✅ R-ShapeStable: `f(c, *p)` with `p` a borrow into `*c`'s payload: the callee changes the variant once it runs, and `*p` is read before (value 4)
// Every argument is evaluated before the callee writes through any (R-ShapeStable clause 5), so the copy out of `*p` is no use after the write. `f(&mut *c, *p)` was accepted and the bare `c` was R-Escape: its shapes were retired where it was evaluated.
//~ OUTCOME value 4
enum O: forget copy { N, S(Int) }
struct C: forget { o: O }
fn peek(c: &C, z: &Int) -> &Int { match &c.o { S(x) => x, N => z } }
fn put(c: &mut C, a: Int) -> Int { c.o = N; a }
fn go(c: &mut C) -> Int { let z = 9; let p = peek(&*c, &z); put(c, *p) }
fn main() -> Int { let c = C { o: S(4) }; go(&mut c) }
