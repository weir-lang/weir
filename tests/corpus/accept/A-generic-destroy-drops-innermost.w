// corpus.md §5.K.150 A-generic-destroy-drops-innermost ✅ R-DropRow: the bound's capability is the innermost of its effect in scope, or the first in `destroy[…]`, with another of that effect beside it
// The neighbours of R-generic-destroy-drops-shadowed and -pool-order: another `Lg` in scope, `lg2` (`Bad`), is outside the glue's reach when the bound's `lg` is the innermost (`destroy x`) or the pool's first (`destroy[lg, lg2] y`, whose `lg2` the bound does not name), so both runs log through `HLg`; `first` declares `lg` innermost too, as the hand monomorphiser (`tests/metamorphic.rs`) reads a `T` operand's pool as lexical (decision 1490).
//~ OUTCOME value ()
//~ TRACE x, y
effect Lg { fallible op log(m: Str) -> Unit; }
handler HLg for Lg shared { tail log(m: Str) { event(m) } }
handler Bad for Lg shared { fallible log(m: Str) { abort(()) } }
struct G: destruct { m: Str } drop[l: Lg] { l.log(self.m) }
struct U: destruct { x: Int }
fn inner<T: portable drops {lg}>[lg2: Lg, lg: Lg](x: T) -> Unit { let u = U { x: 1 }; destroy[lg2] u; destroy x }
fn first<T: portable drops {lg}>[lg2: Lg, lg: Lg](y: T) -> Unit { destroy[lg, lg2] y }
fn main() -> Unit {
    with lg = HLg {
        with bad = Bad {
            inner<G>[bad, lg](G { m: "x" });
            first<G>[bad, lg](G { m: "y" })
        }
    }
}
