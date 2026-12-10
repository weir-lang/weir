// corpus.md §5.J R-store-ref-target-read-through-box ❌ R-Escape: a borrow stored into an arena's `Ref` target, read back through a box holding a copy of the `Ref`, leaves its block (decision 11850)
// The read `bx.r` passes the box and then the `Ref`, so it carries what the arena gained (R-Store clause 3); the handle `r` and the box carry only `k`. R-Store at 8c66da760.
//~ ERROR R-Escape @17
//~ UNCHECKED violation borrow-liveness
struct S: forget copy { r: &Int }
fn main[al: Alloc, fr: Free]() -> Int {
    let k = 1;
    let b = {
        let x = 5;
        let t = arena[al]();
        let r = alloc_ref(t, S { r: &k });
        let bx = new[al] (r);
        r.r = &x;
        let b = bx.r;
        destroy bx;
        destroy t;
        b
    };
    let z = 9;
    *b
}
