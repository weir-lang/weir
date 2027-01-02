// corpus.md §5.W.17 R-override-answers-a-borrow ❌ R-Override: a function that answers its trait's `Self` may, at a type that holds a borrow, answer one of another argument

// `Same__pick`'s result is a `Self`, which its caller takes to hold what the `Self` it gave holds, and nothing of `b` (R-Store clause 19). At `&mut Int` it is `b` (clause 7): `r` outlives `two`.
// --- shared setup ---
effect Same<Self_> { tail op same(__self: &Self_, o: &Self_) -> Bool row {}; }
// --- case ---
//~ ERROR R-Override @11
//~ UNCHECKED violation borrow-liveness
handler Same__M for Same<&mut Int> shared { tail same(__self: & &mut Int, o: & &mut Int) { true } }
fn Same__pick<Self_: forget>[Same: Same<Self_> row {diverge}](a: Self_, b: &mut Int) -> Self_ { let _ = Same.same(&a, &a); *b = 3; a }
fn Same__M__pick[Same: Same<&mut Int> row {diverge}](a: &mut Int, b: &mut Int) -> &mut Int { b }
canon Same<&mut Int> = Same__M { Same__pick = Same__M__pick };
fn main() -> Int { let one = 1; let r = with h = canon Same<&mut Int> { let two = 2; Same__pick<&mut Int>[h](&mut one, &mut two) }; *r }
