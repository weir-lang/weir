// corpus.md §5.G R-dyn-callee-mut-ref ❌ R-Escape: R-Dyn clause 10, a `dyn mut` box called through an `&mut` while an argument destroys the box and names another by the borrow
//~ ERROR R-Escape @9
//~ UNCHECKED violation object-liveness
fn main[al: Alloc, f: Free]() -> Int {
    let c = 0;
    let g = dyn[al] mut |x: Int| -> Int { c = c +% x; c };
    let h = dyn[al] mut |x: Int| -> Int { c = c +% x; c };
    let r = &mut g;
    let v = r({ r = &mut h; destroy g; 1 });
    destroy h;
    v
}
