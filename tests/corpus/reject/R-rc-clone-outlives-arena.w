// corpus.md §5.K.14 R-rc-clone-outlives-arena ❌ R-Escape
// `d` is an `rc_clone` of `c` in arena `a`; `destroy a` releases the arena while `d` is live, so `d.x` and `destroy[] d` use released storage (region-liveness).
//~ ERROR R-Escape @13
//~ ERROR R-Escape @14
//~ UNCHECKED violation region-liveness
struct P: forget { x: Int }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let c = with a { rc[a.alloc](P { x: 1 }) };
    let d = rc_clone(&c);
    destroy[] c;
    destroy a;
    let x = d.x;
    destroy[] d;
    x
}
//| struct P: forget { x: Int }
