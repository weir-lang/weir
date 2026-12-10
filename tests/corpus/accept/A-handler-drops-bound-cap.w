// corpus.md §5.K.33 A-handler-drops-bound-cap ✅ R-DropRow: a generic handler's `T: drops {lg}` names its capability parameter `lg: Lg`, which admits `T` in a field `WithLg<T>` (declaration) and in `finally`'s `let w: WithLg<T>` (body), whose struct bound is `drops {Lg}` (value 1, trace `lg`)
// (kills `check_decls`'s and `check_handler_unit`'s `caps` deletions from the handler's `UnitScope`: without the handler's capability parameters `lg` names nothing, so `WithLg<T>` does not admit `T`'s `drops` bound)
//~ OUTCOME value 1
//~ TRACE lg
effect Lg { tail op log(m: Str) -> Unit; }
effect Get { tail op get() -> Int; }
handler HLg for Lg { tail log(m: Str) { event(m) } }
struct G: destruct { m: Str } drop[l: Lg] { l.log(self.m) }
struct WithLg<T>: destruct { v: T }
handler H<T: drops {lg}>[lg: Lg](w: WithLg<T>) for Get destruct { tail get() { 1 } finally { let w: WithLg<T> = self.w; destroy w } }
fn main() -> Int {
    with l = HLg { with h = H<G>[l](WithLg<G> { v: G { m: "lg" } }) { h.get() } }
}
