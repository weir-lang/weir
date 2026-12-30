// corpus.md §5.K.208 A-footprint-write-of-a-field-beside-by-a-call ✅ the arm borrows the payload of `s.a` while `set`, whose body writes `s.b` alone, is called: what a callee writes says which variants may change (value 3)
// Found by breaking the self-hosted check: without what `is_known` (shape.weir) says it told otherwise, and no case or generated program of the suites showed it.
//~ OUTCOME value 3
enum E: forget copy { A(Int), B }
struct S: forget { a: E, b: E }
fn set(s: &mut S) -> Unit { s.b = B; }
fn f(s: &mut S) -> Int { match &s.a { A(n) => { set(s); *n }, B => 0 } }
fn main() -> Int { let s = S { a: A(3), b: A(1) }; f(&mut s) }
