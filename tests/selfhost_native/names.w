// A call named as a built-in is the built-in whatever is in scope, and a name is its innermost
// binding, which ends with its block.
fn main() -> Int {
    let bit_and = |a: Int, b: Int| -> Int { 100 };
    let x = 1;
    let y = { let x = 10; for x in 0..3 { let x = x; event("turn") }; x };
    let f = |x: Int| -> Int { x +% y };
    let g = |y: Int| -> Int { f(y) +% x };
    bit_and(6, 3) +% g(100)
}
