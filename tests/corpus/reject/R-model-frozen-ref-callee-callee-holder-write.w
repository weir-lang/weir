// corpus.md §5.K.197 R-model-frozen-ref-callee-callee-holder-write ❌ W-Type, R-Spawn: a callee hands its parameter `h: &Ref[_] S2` on to a callee that writes through the cell's `&mut n`, then reads through `h` (hole 6724)
// W-Type rejects `poke`'s write, an `&mut` reached through the cell being read-only there (W-Type clause 15), the one report. Until decision 7770 deleted the route, R-Loan also reported `poke(h)`: it ended `h`'s own loan of its referent once the call had taken it, as for a caller's `w = &b`. Unchecked, frozen-referent reports the read.
//~ ERROR W-Type @8
//~ ERROR R-Spawn @9
//~ ERROR R-Spawn @14
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
fn poke(h: &Ref[_] S2) -> Unit { *(*h).r = 5 }
fn wr(h: &Ref[_] S2) -> Int { poke(h); *(*h).r }
fn main[al: Alloc]() -> Int {
    let n = 0;
    let a = arena[al]();
    let b = alloc_ref(a, S2 { r: &mut n });
    wr(&b)
}
