// corpus.md §5.K.150 R-generic-destroy-drops-pool-order ❌ R-DropRow: `destroy[lg2, lg] x` of a `T: drops {lg}`: the glue takes the pool's first `Lg`, `lg2`
// `destroy[lg2, lg] x` of `x: T` with `T: drops {lg}` supplies `lg`, but `G`'s glue takes the pool's first `Lg`, `lg2`: naming the bound's capability somewhere in `caps` is not giving it to the glue (decision 1490; was accepted, cleanup-escape).
//~ ERROR R-DropRow @9
//~ UNCHECKED violation cleanup-escape
effect Lg { fallible op log(m: Str) -> Unit; }
handler HLg for Lg shared { tail log(m: Str) { event(m) } }
handler Bad for Lg shared { fallible log(m: Str) { abort(()) } }
struct G: destruct { m: Str } drop[l: Lg] { l.log(self.m) }
fn ret_lg<T: portable drops {lg}>[lg: Lg, lg2: Lg](x: T) -> Unit { destroy[lg2, lg] x }
fn main() -> Unit {
    with lg = HLg {
        with bad = Bad {
            ret_lg<G>[lg, bad](G { m: "lg" })
        }
    }
}
