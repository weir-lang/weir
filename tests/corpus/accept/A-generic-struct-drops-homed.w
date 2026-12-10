// corpus.md §5.V A-generic-struct-drops-homed ✅ R-DropRow
// An unhomed generic struct `Plain<T: drops {Lg}>` admits a type whose destructor performs `Lg`.
//~ OUTCOME value ()
//~ TRACE lg
effect Lg { tail op log(m: Str) -> Unit; }
handler HLg for Lg { tail log(m: Str) { event(m) } }
struct G: destruct { m: Str } drop[l: Lg] { l.log(self.m) }
struct Plain<T>: destruct { v: T }
fn main() -> Unit {
    with l = HLg {
        let pl = Plain<G> { v: G { m: "lg" } };
        destroy pl
    }
}
