// corpus.md §5.W.19 A-oncecell-glue-destroys-box ✅ R-DropRow: a `OnceCell` of boxes destroys its value with the cell (the glue's `destroy_raw` charges `droprow(Box[heap] P)` to its `Free[home]`); a value `once_try_set` hands back is the caller's, and an unset cell's glue destroys nothing
// Trace: the handed-back box (`2`), then the cell's (`1`); the unset cell adds no event.
//~ OUTCOME value 1
//~ TRACE 2, 1
use std::cell::{OnceCell::new as once_new, OnceCell::try_set as once_try_set, OnceCell::set as once_set, OnceCell::get as once_get};
struct P: destruct { v: Int } drop { if self.v == 1 { event("1") } else { event("2") } }
fn main[al: Alloc, f: Free, p: Panic]() -> Int {
    let c = once_new<Box[heap] P>[al]();
    let u = once_new<Box[heap] P>[al]();
    once_set<Box[heap] P>[p](&c, new[al] P { v: 1 });
    match once_try_set<Box[heap] P>(&c, new[al] P { v: 2 }) { Ok(_) => (), Err(b) => destroy b };
    let r = match once_get<Box[heap] P>(&c) { Some(b) => (**b).v, None => 0 };
    destroy[f] u;
    destroy[f] c;
    r
}
//| struct P { v: Int } drop { if self.v == 1 { event("1") } else { event("2") } }
//| fn main() -> Int with Alloc, Panic {
//|     let c = OnceCell::new();
//|     let u: OnceCell<Box<P>> = OnceCell::new();
//|     c.set(new P { v: 1 });
//|     match c.try_set(new P { v: 2 }) { Ok(_) => (), Err(b) => destroy b }
//|     let r = match c.get() { Some(b) => b.v, None => 0 };
//|     destroy u;
//|     destroy c;
//|     r
//| }
