// corpus.md §5.W.3 A-fact-ensured-ghost-of-a-signed-type ✅ `b` is an `Int`, and the test says that it is at least 1
//~ OUTCOME value 5
fn f(a: Int, b: Int) -> Int ensures result <= b { b }
fn g(b: Int) -> Int { let r = f(0, b); if b >= 1 { sub_proved(b, 1) +% r } else { 0 } }
fn main() -> Int { g(3) }
