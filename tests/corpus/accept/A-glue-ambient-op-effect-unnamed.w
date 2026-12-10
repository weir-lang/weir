// corpus.md §5.K.168 A-glue-ambient-op-effect-unnamed ✅ R-glue-region-ambient-op-effect's neighbour: `G`'s glue takes `m: Mk`, naming no region, so the innermost `Mk` serves it, and the glue's `mk` allocates through it
// Decision 2822. Only a parameter naming a region asks for an `Alloc` or `Free` serving it (R-DropRow clause 15): trace `g`.
//~ OUTCOME value 0
//~ TRACE g
struct I: forget { n: Int }
effect Mk { tail op mk() -> Box[_] I; }
handler HM[a: Alloc] for Mk region a { tail mk() { new[a] I { n: 1 } } }
struct G: destruct { n: Int } drop[m: Mk] { event("g") }
fn main[al: Alloc]() -> Int {
    let g = G { n: 1 };
    with m = HM[al] { destroy g };
    0
}
