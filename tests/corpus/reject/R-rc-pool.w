// corpus.md §5.K.14 R-rc-pool ❌ R-RegionRef
// `rc` rejects a pool owner (`gen_new` is the pool's handle). Unchecked, the run is silent: no monitor fires, so this reject is static only.
//~ ERROR R-RegionRef @7
struct P: forget { x: Int }
fn main[al: Alloc]() -> Int {
    let p = pool[al]();
    let c = with p { rc[p.alloc](P { x: 1 }) };
    let x = c.x;
    destroy[] c;
    destroy p;
    x
}
//| struct P: forget { x: Int }
