// corpus.md §5.K.151 A-generic-destroy-drops-other-effect-args ✅ R-DropRow: a capability of the bound's effect at other type arguments, innermost in scope or first in `destroy[…]`, serves no `T` the bound's `Lg<Str>` destroys
// R-generic-destroy-drops-shadowed's neighbour across effect arguments: `n: Lg<Int>` is innermost in `inner` and first in `first`'s pool, but glue and box reclaim take a capability per instance up to regions, and `G`'s glue needs `Lg<Str>`, so both runs log through `lg` (decision 1540). (kills `src/check/drops.rs` `replace != with ==` in `Checker::check_destroy_value`'s `first`, which took any capability of the bound's effect as shadowing it)
//~ OUTCOME value ()
//~ TRACE int, x, y
effect Lg<T> { tail op log(m: T) -> Unit; }
handler HLg for Lg<Str> shared { tail log(m: Str) { event(m) } }
handler NLg for Lg<Int> shared { tail log(m: Int) { event("int") } }
struct G: destruct { m: Str } drop[l: Lg<Str>] { l.log(self.m) }
fn inner<T: portable drops {lg}>[lg: Lg<Str>, n: Lg<Int>](x: T) -> Unit { n.log(1); destroy x }
fn first<T: portable drops {lg}>[lg: Lg<Str>, n: Lg<Int>](y: T) -> Unit { destroy[n, lg] y }
fn main() -> Unit {
    with lg = HLg {
        with n = NLg {
            inner<G>[lg, n](G { m: "x" });
            first<G>[lg, n](G { m: "y" })
        }
    }
}
