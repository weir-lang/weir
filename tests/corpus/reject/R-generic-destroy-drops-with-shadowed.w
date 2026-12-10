// corpus.md §5.K.150 R-generic-destroy-drops-with-shadowed ❌ R-DropRow: `destroy x` of a `T: drops {lg}` inside a `with` of another `Lg`: the glue takes the handler's capability
// As R-generic-destroy-drops-shadowed with the shadowing `Lg` a handler the generic body installs around the `destroy`: `G`'s glue takes `h`, which the caller never saw (decision 1490; was accepted, cleanup-escape).
//~ ERROR R-DropRow @9
//~ UNCHECKED violation cleanup-escape
effect Lg { fallible op log(m: Str) -> Unit; }
handler HLg for Lg shared { tail log(m: Str) { event(m) } }
handler Bad for Lg shared { fallible log(m: Str) { abort(()) } }
struct G: destruct { m: Str } drop[l: Lg] { l.log(self.m) }
fn ret_lg<T: portable drops {lg}>[lg: Lg](x: T) -> Unit { with h = Bad { destroy x } }
fn main() -> Unit {
    with lg = HLg {
        ret_lg<G>[lg](G { m: "lg" })
    }
}
