// corpus.md §5.W.17 A-trait-row-marks-no-impl ✅ R-Canon clause 2, R-HandOut clause 7: effects whose ops declare `row {}` are trait effects with no `canon` naming them, so a generic `fold` over two of them, stepping its accumulator through `&mut acc`, checks (decision 4095)
// Without the `row {}` declarations neither effect is a trait effect (no `canon` names them), so `next`'s and `call`'s results may borrow the capability state and the loop is R-Loan. The surface writes `row {}` on every trait op, so a library trait with no impl in the program is still one. Value 0.
//~ OUTCOME value 0
// --- shared setup ---
effect Iter<Self_, T> { tail op next(__self: &mut Self_) -> Option<T> row {}; }
effect Fn2<Self_, A, B, R> { tail op call(__self: &mut Self_, a: A, b: B) -> R row {}; }
fn fold<I, F, A, B>[it: Iter<I, A> row {diverge}, f: Fn2<F, &mut B, A, Unit> row {diverge}](i: I, init: B, g: F) -> B {
    let j = i;
    let h = g;
    let acc = init;
    loop { match it.next(&mut j) { Some(v) => f.call(&mut h, &mut acc, v), None => { destroy j; destroy h; return acc } } }
}
fn main() -> Int { 0 }
