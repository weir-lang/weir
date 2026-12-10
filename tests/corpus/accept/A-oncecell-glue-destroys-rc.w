// corpus.md §5.W.19 A-oncecell-glue-destroys-rc ✅ R-DropRow: a `OnceCell` holding an `Rc` drops its count with the cell; the payload's glue runs when the last handle (here the clone the program kept) goes
// The kept clone is destroyed after the cell, and only then does the payload's glue run.
//~ OUTCOME value 3
//~ TRACE cell gone, payload
use std::cell::{OnceCell::new as once_new, OnceCell::set as once_set, OnceCell::get as once_get};
struct P: destruct { v: Int } drop { event("payload") }
fn main[al: Alloc, f: Free, p: Panic]() -> Int {
    let c = once_new<Rc[heap] P>[al]();
    let r = rc[al](P { v: 3 });
    let kept = rc_clone(&r);
    once_set<Rc[heap] P>[p](&c, r);
    let v = match once_get<Rc[heap] P>(&c) { Some(x) => (**x).v, None => 0 };
    destroy[f] c;
    event("cell gone");
    destroy kept;
    v
}
