// corpus.md §5.K.208 R-overflow-fact-in-a-guard-of-a-called-parameter ❌ R-OverflowFact: a guard divides by a local that is 0 on each path that may reach it
// Found by breaking the self-hosted check: with a mutant of `runs_at` (install.weir) it told otherwise, and no case of a bounded pass showed it.
//~ ERROR R-OverflowFact @6
//~ UNCHECKED outcome
fn helper(g: fn() -> Unit) -> Unit {
    let d = 0; g()  on_abort { let q = div_proved(10, d);};}
fn main() -> Unit {}
