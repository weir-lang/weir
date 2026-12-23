// A field a `drop` block moves on some path only is destroyed on the others, and one it gives back
// is destroyed again; a loop decides it anew each turn.
struct L: destruct { n: Int } drop { if self.n == 1 { event("l1") } else { event("l2") } }
struct O: destruct { a: L, b: L, k: Int } drop { let i = 0; loop { i = i +% 1; if i == self.k { break } else { () }; let x = self.a; destroy x; self.a = L { n: i }; if i == 4 { let y = self.a; destroy y; return } else { () } } }
fn mk(k: Int) -> Unit { let o = O { a: L { n: 1 }, b: L { n: 2 }, k: k }; destroy o; event("-") }
fn main() -> Int { mk(1); mk(3); mk(9); 1 }
