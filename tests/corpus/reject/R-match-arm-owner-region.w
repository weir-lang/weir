// corpus.md §5.T R-match-arm-owner-region ❌ R-Escape

// An arena bound by a `match` arm pattern ends with the arm, so the arm's value may not name its region: arm ends run a block end's obligations (decision 257). Region-liveness monitor.
//~ ERROR R-Escape @9
//~ UNCHECKED violation region-liveness
struct P: forget { x: Int }
fn main[al: Alloc]() -> Int {
    let o = Some<Arena>(arena[al]());
    let r = match o { Some(a) => alloc_ref(a, P { x: 1 }), None => loop { () } };
    r.x
}
