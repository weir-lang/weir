// corpus.md §5.D.1 R-pool-handle-outlives-owner ❌ R-Escape, R-Store
// A `Gen[p] T` handle is `copy` and `forget`, so nothing consumes it at `destroy p`, but `lost_dep` and `outlives_region` track `p`'s region on `Gen[p] T`: dereferencing `g` after `destroy p` or returning `g` out of `p`'s block is R-Escape (`UNCHECKED violation region-liveness`).
//~ ERROR R-Escape @16
//~ ERROR R-Store @23
//~ ERROR R-Escape @32
//~ ERROR R-Escape @41
//~ UNCHECKED violation region-liveness
struct Item: forget copy { v: Int }
struct HoldRef: forget copy { r: &Int }
struct DropRef: destruct { r: &Int } drop { event("drop_ref") }
fn escape_block[al: Alloc]() -> Int {
    let g = {
        let p = pool[al]();
        let h = gen_new(p, Item { v: 1 });
        destroy p;
        h
    };
    let _ = g;
    0
}
fn set_borrow_escape[pn: Panic](p: &Pool, g: Gen[p] HoldRef) -> Unit {
    let x = 1;
    let _ = gen_set[pn](g, HoldRef { r: &x });
    ()
}
fn set_drop_borrow_escape[al: Alloc, pn: Panic]() -> Unit {
    let y = 1;
    let p = pool[al]();
    let g = gen_new(p, DropRef { r: &y });
    {
        let z = 2;
        let old = gen_set[pn](g, DropRef { r: &z });
        destroy old
    };
    destroy p
}
fn main[al: Alloc, pn: Panic]() -> Int {
    let p = pool[al]();
    let g = gen_new(p, Item { v: 5 });
    destroy p;
    gen_get[pn](g).v
}
