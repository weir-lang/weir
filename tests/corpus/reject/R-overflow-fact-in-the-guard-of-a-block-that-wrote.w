// corpus.md §5.K.208 R-overflow-fact-in-the-guard-of-a-block-that-wrote ❌ R-OverflowFact: a guard on a block divides by a local that the block writes before the call that may abort
// Found by breaking the self-hosted check: with a mutant of `guarded` (install.weir) it told otherwise, and no case of a bounded pass showed it.
//~ ERROR R-OverflowFact @6
//~ UNCHECKED outcome
fn helper(g: fn() -> Unit) -> Unit {
    let d = 0; g  on_abort { let q = div_proved(10, d);};
    let e = 0;
    { e = 1; g() } on_abort { let q = div_proved(10, e);};}
fn main() -> Unit {}
