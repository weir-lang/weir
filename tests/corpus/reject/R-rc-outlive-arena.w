// corpus.md §5.K.14 R-rc-outlive-arena ❌ R-Escape
// `c` is an Rc cell in arena `a`; `destroy a` releases the arena while `c` is still live, so `c.x` and `destroy[] c` use released storage (region-liveness).
//~ ERROR R-Escape @11
//~ ERROR R-Escape @12
//~ UNCHECKED violation region-liveness
struct P: forget { x: Int }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let c = with a { rc[a.alloc](P { x: 1 }) };
    destroy a;
    let x = c.x;
    destroy[] c;
    x
}
//| struct P: forget { x: Int }
