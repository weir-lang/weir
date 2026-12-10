// corpus.md §5.K.168 R-glue-region-ambient-op-effect ❌ R-DropRow: `G`'s glue takes `m: Mk[heap]`, and `Mk`'s capability carries the region its `_` was fixed to, which the run time does not record, so none serves `heap`
// Decision 2822 (hole). The checker read a served region off every capability that carries one (an effect whose ops name `_`, R-Home clause 14), the run time only off an `Alloc` or `Free` (`Inst::region`): glue resolution now admits only those for a region it names (R-DropRow clause 15).
//~ ERROR R-DropRow @12
//~ UNCHECKED violation ambient
// Accepted at ab613238 (`violation[ambient]` explored; outside the native slice, `no `Mk` capability for drop of `G``).
struct I: forget { n: Int }
effect Mk { tail op mk() -> Box[_] I; }
handler HM[a: Alloc] for Mk region a { tail mk() { new[a] I { n: 1 } } }
struct G: destruct { n: Int } drop[m: Mk[heap]] { event("g") }
fn main[al: Alloc]() -> Int {
    let g = G { n: 1 };
    with m = HM[al] { destroy g };
    0
}
