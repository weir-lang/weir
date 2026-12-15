// corpus.md §5.T R-shape-ref-op-result ❌ R-ShapeStable, W-Type, R-HandOut
// A clause cannot hand out a borrow into an enum taken through a `Ref[r]` field.
//~ ERROR R-HandOut @10
//~ ERROR R-ShapeStable @10
//~ ERROR W-Type @10
//~ UNCHECKED violation shape
enum Opt: forget copy { Full(Int), Empty }
struct Cell: forget copy { slot: Opt }
effect Get { tail op get() -> &mut Opt; }
handler H<r: region>(mut c: Ref[r] Cell) for Get { tail get() { &mut self.c.slot } }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let c = alloc_ref(a, Cell { slot: Full(4) });
    with h = H(c) {
        let o = h.get();
        match &mut *o {
            Full(p) => { c.slot = Empty; *p },
            Empty => 0,
        }
    }
}
