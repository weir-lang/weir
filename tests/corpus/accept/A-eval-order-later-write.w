// corpus.md §5.M.5 A-eval-order-later-write ✅ Operands are evaluated left to right: a variable read before a later operand writes it keeps the value it had (value 12039)
// `bump` writes `x` through its capture, and a block operand assigns it. The interpreter reads `x` where the operand is evaluated; native lowering read a variable where the operator or call consumed it, after the later operand ran (decision 578, found by the generator, seed 5876). Here `x +% bump()` is 1 + 0, `two(x, bump())` is 2·10 + 0, `x +% { x = 9; 0 }` is 3 + 0, and `x` ends 9.
//~ OUTCOME value 12039
fn two(a: Int, b: Int) -> Int { a *% 10 +% b }
fn main() -> Int {
    let x = 1;
    let bump = || -> Int { x = x +% 1; 0 };
    let r1 = x +% bump();
    let r2 = two(x, bump());
    let r3 = x +% { x = 9; 0 };
    r1 *% 10000 +% r2 *% 100 +% r3 *% 10 +% x
}
