// corpus.md §5.S.2 R-loan-received-clause-shared-rc ❌ W-Type, R-Spawn: a clause receiving `& &Rc[heap] S2` writes through the `&mut` the `Rc` holds, then reads it through `**x` (hole 7133: G5)
// The clause receives `x` with the perform site's frame as its home (`Home::Frame`), one stand-in per position. W-Type rejects the write through the `&mut` past the handle (W-Type clause 15), the one report: R-Loan's at the read, the write ending the loans taken at each shared position above the handle, went with those entry loans (decision 7770). Unchecked, frozen-referent reports the read. Witness: spikes/r7100-entry/s-clause-sRc.w (cell G5, spikes/r7100-entry/entry-audit.md).
//~ ERROR W-Type @10
//~ ERROR R-Spawn @18
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
effect Poke { tail op poke(x: & &Rc[heap] S2) -> Int; }
handler HP for Poke {
    tail poke(x: & &Rc[heap] S2) {
        *(**x).r = 5;
        *(**x).r
    }
}
fn main[al: Alloc]() -> Int {
    let n = 0;
    let b = rc[al](S2 { r: &mut n });
    let rb = &b;
    let v = with c = HP { c.poke(&rb) };
    destroy b;
    v
}
