// corpus.md §5.T R-match-arm-owner-homed ❌ R-Escape

// A homed `N[a]` whose region is owned by a `match` arm binder is the arm's value (decision 257). Region-liveness monitor.
//~ ERROR R-Escape @10
//~ UNCHECKED violation region-liveness
struct P: forget { x: Int }
struct N: forget copy { p: Ref[home] P }
fn main[al: Alloc]() -> Int {
    let o = Some<Arena>(arena[al]());
    let n = match o { Some(a) => { let m: N[a] = N { p: alloc_ref(a, P { x: 3 }) }; m }, None => loop { () } };
    n.p.x
}
