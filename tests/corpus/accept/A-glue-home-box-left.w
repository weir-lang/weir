// corpus.md §5.K.168 A-glue-home-box-left ✅ R-glue-body-home-box-free's neighbour: the glue leaves the box in `self`, so the fields' destruction after the body reclaims it through the destroy site's `fr`
// Decision 2821. The fields a glue body does not move out are destroyed with the destroy's capabilities (R-DropRow clause 9): trace `g`.
//~ OUTCOME value 0
//~ TRACE g
struct P: forget { x: Int }
struct G: destruct { b: Box[home] P } drop { event("g") }
fn main[al: Alloc, fr: Free]() -> Int {
    let g: G[heap] = G { b: new[al] P { x: 1 } };
    destroy g;
    0
}
