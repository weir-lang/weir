// corpus.md §5.K.33 A-enum-drops-bound-payload ✅ R-DropRow: a generic enum's `T: drops {Lg}` names an effect, which admits `T` in a payload `WithLg<T>` whose struct bound is `drops {Lg}` (value `()`, trace `lg`)
// (kills `check_decls`'s `of` deletion from the enum's `UnitScope`: read as a code unit's, the bound's `Lg` names a capability parameter the enum does not have, so `WithLg<T>` does not admit it)
//~ OUTCOME value ()
//~ TRACE lg
effect Lg { tail op log(m: Str) -> Unit; }
handler HLg for Lg { tail log(m: Str) { event(m) } }
struct G: destruct { m: Str } drop[l: Lg] { l.log(self.m) }
struct WithLg<T>: destruct { v: T }
enum E<T>: destruct { A(WithLg<T>), B }
fn main() -> Unit {
    with l = HLg { let e = A<G>(WithLg<G> { v: G { m: "lg" } }); destroy e }
}
