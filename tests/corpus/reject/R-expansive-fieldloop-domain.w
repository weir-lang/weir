// corpus.md §5.K.34 R-expansive-fieldloop-domain ❌ W-Type: a field loop over `W<W<T>>` in `grow`, which `W`'s drop glue calls at `T`, is an expansive use
// As R-expansive-canon-targ with the type written in `fields<…>()` (W-Type, finite instantiation). (kills `src/check/finite.rs:129:13: delete match arm ExprKind::FieldLoop{domain:LoopDomain::Variants(t, s) | LoopDomain::Fields(t, s), ..} | ExprKind::Reflect(ReflectQuery::TypeName(t, s)) in block_uses`)
//~ ERROR W-Type @5
struct W<S>: destruct { x: Int } drop { grow<S>() }
fn grow<T>() -> Unit { comptime for f in fields<W<W<T>>>() { () } }
fn main() -> Int { 0 }
