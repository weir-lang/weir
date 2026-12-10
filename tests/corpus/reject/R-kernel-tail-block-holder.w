// corpus.md §5.K.68 R-kernel-tail-block-holder ❌ R-Escape: a block's tail is a block, whose `let` `x` the enclosing block's `r` comes to borrow: the tail block ends first, with `r` holding `&x`
// A block's tail that is itself a block is a scope of its own, ended before the enclosing block: a local of the enclosing block, which outlives it, may not hold a borrow of its locals there (R-Escape clauses 10, 11; `leave_block`), though nothing reads `r` after. `weir kernel` exports a tail as `(); e`, and `KW.check` continued the enclosing block's `let` chain into the tail block's, so `r` and `x` ended together and it reported nothing (model gap since the model's first `let` chains; decision 2380). Static only: `r` is dead where `x` ends.
//~ ERROR R-Escape @9
fn main() -> Int {
    let a = 2;
    let r = &a;
    {
        let x = 3;
        r = &x;
        *r
    }
}
