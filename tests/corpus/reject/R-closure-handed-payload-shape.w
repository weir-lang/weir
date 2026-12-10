// corpus.md §5.K.59 R-closure-handed-payload-shape ❌ R-Loan: a closure writing `e` is called with a payload borrow of `e` as its argument
// The handing check keeps the loan `p` holds (another operand's), so only the variant the called closure's run retires (`code_runs`) leaves `p` dead where `*p` reads it after the call (R-ShapeStable clause 5, decision 665). Since decision 740 the body runs at the call, where its write to `e` ends the shared loan `p` holds: R-Loan at `*p`, where R-Escape was. Shape monitor. (kills `replace closure.is_some() || l.kind.is_node() with (l.kind.is_node())` and `replace closure.is_some() with closure.is_none()` at src/check/expr.rs:2263)
//~ ERROR R-Loan @12
//~ ERROR R-Loan @13
//~ UNCHECKED violation shape
enum Opt: forget copy { Full(Int), Empty }
fn main() -> Int {
    let e = Full(4);
    let w = |x: &Int| -> Unit { e = Empty };
    match &e {
        Full(p) => {
            w(p);
            *p
        },
        Empty => 0,
    }
}
