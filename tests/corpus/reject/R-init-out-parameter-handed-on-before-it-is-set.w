// corpus.md §5.K.208 R-init-out-parameter-handed-on-before-it-is-set ❌ R-Init: `f` lends its unset `&out` parameter to `sp`, which is to fill it and never does: the read is told and so is each parameter left unset
// Found by breaking the self-hosted check: with a mutant of `refills` (flow.weir) it told otherwise, and no case of a bounded pass showed it.
//~ ERROR R-Init @7
//~ ERROR R-Init @8
//~ UNCHECKED outcome
struct S: forget copy {}
fn sp(p: &out &mut S, q: &mut S) -> Unit {}
fn f(p: &out S, q: &mut S) -> Unit { sp(&mut p, q);}
fn main() -> Int { 0}
