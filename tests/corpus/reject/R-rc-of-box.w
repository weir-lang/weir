// corpus.md §5.O.3 R-rc-of-box ❌ R-Escape

// An arena `rc` of a box (admitted since decision 642: the payload's glue runs at the last handle, R-RegionRef clause 10): the clone `d` keeps the cell alive past `destroy a`, which is R-Escape. The unchecked run releases `a` while the payload's box is still owned: `region-liveness` fires at `destroy a`, the box never freed.
//~ ERROR R-Escape @13
//~ UNCHECKED violation region-liveness
struct P: forget { x: Int }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let r = with a { rc[a.alloc](new[a.alloc] P { x: 1 }) };
    let d = rc_clone(&r);
    destroy[] r;
    destroy a;
    destroy[] d;
    1
}
