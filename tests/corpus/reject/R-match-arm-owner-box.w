// corpus.md §5.T R-match-arm-owner-box ❌ R-Escape

// A `Box[a]` allocated in an arena bound by a `match` arm pattern is the arm's value; the region is released at the arm's end while the box is owned (decision 257). Region-liveness monitor.
//~ ERROR R-Escape @9
//~ UNCHECKED violation region-liveness
struct P: forget { x: Int }
fn main[al: Alloc]() -> Int {
    let o = Some<Arena>(arena[al]());
    let b = match o { Some(a) => with a { new[a.alloc] P { x: 6 } }, None => loop { () } };
    let v = b.x;
    forget b;
    v
}
