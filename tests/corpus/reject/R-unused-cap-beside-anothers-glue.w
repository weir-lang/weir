// corpus.md §5.K.17 R-unused-cap-beside-anothers-glue ❌ R-UnusedCap: the `Free` of a function that destroys a value whose glue takes a `Tick` alone is unused, whatever the glue of another type takes (R-UnusedCap clause 2, decision 17144; found by the fuzzer)
//~ ERROR R-UnusedCap @9
//~ UNCHECKED outcome

effect Tick { tail op tick(n: Int) -> Unit; }
handler Rec for Tick { tail tick(n: Int) { event("tick") } }
struct D: destruct { v: Int } drop[t: Tick] { t.tick(self.v) }
struct G: destruct { v: Int } drop[f: Free] { event("g") }
fn both[t: Tick, f: Free](d: D) -> Unit { destroy d }
fn other[f: Free](g: G) -> Unit { destroy g }
fn main[fr: Free]() -> Int {
    other[fr](G { v: 1 });
    with t = Rec {
        both[t, fr](D { v: 2 });
        ()
    };
    0
}
