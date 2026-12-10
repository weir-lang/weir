// corpus.md §5.S.5 R-owned-cell-dyn-box-replace ❌ W-Type, R-Store: `replace` of a `dyn` closure box in an `Rc` payload (decision 7750)
// A `dyn` box owns storage, so W-Type clause 21 refuses the write; R-Store clause 2 refuses the `&mut` too, since a closure box marked `&` can hold a borrow (an unmarked one cannot: R-Dyn clause 3). No monitor fires: nothing borrows into a closure's box, and `d` reads the field, which holds the new closure.
//~ ERROR R-Store @10
//~ ERROR W-Type @10
struct P: forget { d: Box[heap] dyn & fn[]() -> Int }
fn main[al: Alloc]() -> Int {
    let k = 41;
    let x = rc[al](P { d: dyn[al] & fn[] || -> Int { k +% 1 } });
    let d = &(*x).d;
    let old = replace(&mut (*x).d, dyn[al] & fn[] || -> Int { 0 });
    destroy old;
    let r = d[]();
    destroy x;
    r
}
