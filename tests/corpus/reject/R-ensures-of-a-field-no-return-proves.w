// corpus.md §5.K.208 R-ensures-of-a-field-no-return-proves ❌ R-EnsureFact: `result.hi < 7` fails in both returns, one with `hi` below 8 and one with `hi` 7: the fact is of the field `hi`, the struct's second
// Found by breaking the self-hosted check: with a mutant of `reached` (prove.weir) it told otherwise, and no other case showed it.
//~ ERROR R-EnsureFact @7
//~ UNCHECKED outcome
struct P: forget copy { ok: Bool, hi: usize }
fn f(x: usize) -> P ensures result.hi < 7 {
    if x < 8usize { P { ok: true, hi: x } } else { P { ok: false, hi: 7usize } }
}
fn main() -> usize { f(1usize).hi }
