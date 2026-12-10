// corpus.md §5.K.150 R-generic-destroy-drops-shadowed ❌ R-DropRow, R-UnusedCap: `destroy x` of a `T: drops {lg}` with another `Lg` parameter declared after `lg`: the glue takes that one
// `destroy x` of `x: T` with `T: drops {lg}` resolves `G`'s glue lexically, and the innermost `Lg` in scope is `lg2`, not `lg`: the call checked `G`'s glue against `lg` (`HLg`), the run gave it `lg2` (`Bad`, whose `log` aborts). The fuzzer's finding (seed 20261462, mutant 834485 of R-retire-generic-drops-other-cap), minimised (decision 1490; was accepted, cleanup-escape).
//~ ERROR R-DropRow @10
//~ ERROR R-UnusedCap @10
//~ UNCHECKED violation cleanup-escape
effect Lg { fallible op log(m: Str) -> Unit; }
handler HLg for Lg shared { tail log(m: Str) { event(m) } }
handler Bad for Lg shared { fallible log(m: Str) { abort(()) } }
struct G: destruct { m: Str } drop[l: Lg] { l.log(self.m) }
fn ret_lg<T: portable drops {lg}>[lg: Lg, lg2: Lg](x: T) -> Unit { destroy x }
fn main() -> Unit {
    with lg = HLg {
        with bad = Bad {
            ret_lg<G>[lg, bad](G { m: "lg" })
        }
    }
}
