// corpus.md §5.D.2 R-arc-pool ❌ R-RegionRef: `arc` rejects a pool owner, as `rc` does (R-RegionRef clause 10; decision 777)
// Unchecked, the run is silent: no monitor fires, so this reject is static only (as R-rc-pool).
//~ ERROR R-RegionRef @7
struct P: forget { x: Int }
fn main[al: Alloc]() -> Int {
    let p = pool[al]();
    let c = with p { arc[p.alloc](P { x: 1 }) };
    let x = c.x;
    destroy[] c;
    destroy p;
    x
}
//| struct P { x: Int }
//| fn main() -> Int with Alloc {
//|     let p = pool();
//|     let c = with p { arc(P { x: 1 }) };
//|     let x = c.x;
//|     destroy c;
//|     destroy p;
//|     x
//| }
