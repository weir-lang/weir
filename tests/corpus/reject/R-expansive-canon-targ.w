// corpus.md §5.K.34 R-expansive-canon-targ ❌ W-Type, R-Canon: a canonical installation at `Eq<W<W<T>>>` in `grow`, which `W`'s drop glue calls at `T`, is an expansive use
// Monomorphising `grow<T>` installs at `W<W<T>>`, whose glue calls `grow<W<T>>`, and so on (W-Type, finite instantiation); `Eq` has no `canon` declaration (R-Canon). (kills `src/check/finite.rs:126:13: delete match arm ExprKind::WithCanon{effect, targs, ..} in block_uses`)
//~ ERROR R-Canon @7
//~ ERROR W-Type @7
effect Eq<Self_> { tail op eq(__self: &Self_, o: &Self_) -> Bool; }
struct W<S>: destruct { x: Int } drop { grow<S>() }
fn grow<T>() -> Unit { with h = canon Eq<W<W<T>>> { () } }
fn main() -> Int { 0 }
