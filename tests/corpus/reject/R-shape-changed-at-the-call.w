// corpus.md §5.K.208 R-shape-changed-at-the-call ❌ R-Loan: A-shape-changed-at-the-call's neighbour: `*p` is read again after the call that changed the variant
//~ ERROR R-Loan @8
//~ UNCHECKED violation shape
enum O: forget copy { N, S(Int) }
struct C: forget { o: O }
fn peek(c: &C, z: &Int) -> &Int { match &c.o { S(x) => x, N => z } }
fn put(c: &mut C, a: Int) -> Int { c.o = N; a }
fn go(c: &mut C) -> Int { let z = 9; let p = peek(&*c, &z); let v = put(c, *p); v +% *p }
fn main() -> Int { let c = C { o: S(4) }; go(&mut c) }
