// corpus.md §5.W.25 R-droprow-held-glue-homed ❌ R-DropRow: destroying a homed holder `S[heap]` runs the glue of its field `Calm`, which takes `Panic`, and none is in scope (R-DropRow clause 9)
// The glue of what a homed value holds is supplied as an unhomed one's. Unchecked, ambient reports the glue's `Panic` with none supplied.
//~ ERROR R-DropRow @10
//~ UNCHECKED violation ambient
struct P: forget { x: Int }
struct Calm: destruct {} drop[p: Panic] { event("calm") }
struct S: destruct { c: Calm, h: Box[home] P }
fn main[al: Alloc, fr: Free]() -> Int {
    let s: S[heap] = S { c: Calm {}, h: new[al] P { x: 1 } };
    destroy s;
    1
}
