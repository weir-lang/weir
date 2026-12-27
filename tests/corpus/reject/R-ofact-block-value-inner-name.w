// corpus.md §5.K.207 R-ofact-block-value-inner-name ❌ R-OverflowFact: a block's value is its own `n`, and what is known of the `n` around it says nothing of that
// `n != 0` holds of the parameter, not of the `n` the block declares. (decision 16713).
//~ ERROR R-OverflowFact @5
//~ UNCHECKED violation fact
fn f(n: Int) -> Int { let w = if n == 0 { 1 } else { let n = 0; n }; div_proved(100, w) }
fn main() -> Int { f(5) }
