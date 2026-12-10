// corpus.md §5.K.192 A-block-end-closure-local-starts-nothing ✅ R-Loan: a block ending with a closure local `f` that writes `x` in scope, its value borrowing `x`: nothing runs at the block's end
// Decision 1920 (its survivor's mutant went with the `Spawn` stack's pending children, decision 13500): a block's end runs none of its locals, so `f`'s write to `x` does not end the loan `&x` the block's value holds; were `f` run there, R-Loan would fire @8. Value 2.
//~ OUTCOME value 2
fn main() -> Int {
    let x = 1;
    let v = {
        let f = || -> Unit { x = 2 };
        f();
        &x
    };
    *v
}
