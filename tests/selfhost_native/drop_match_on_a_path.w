// A field a `drop` block takes apart in one branch, destroyed after the other.
enum E: destruct { A(L), B }
struct L: destruct { n: Int } drop { if self.n == 1 { event("l1") } else { event("l2") } }
struct O: destruct { a: E, b: L, k: Int } drop { if self.k == 1 { match self.a { A(l) => { event("m"); destroy l }, B => () } } else { () } }
fn main() -> Int { let o = O { a: A(L { n: 1 }), b: L { n: 2 }, k: 2 }; destroy o; let o2 = O { a: A(L { n: 1 }), b: L { n: 2 }, k: 1 }; destroy o2; 1 }
