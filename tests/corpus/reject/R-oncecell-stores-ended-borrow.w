// corpus.md §5.W.19 R-oncecell-stores-ended-borrow ❌ R-Escape: a cell set to `&x` holds a borrow of `x`, which ends with its block; `once_try_set` stores `v` through `&c`, and its `Mutex` field `stores` is what tells the caller so (R-Store clause 4, R-UnsafeScope clause 4)
// Without that field the program was accepted and its run read `x` after its scope (decision 1980). Unchecked, the borrow-liveness monitor reports the read.
//~ ERROR R-Escape @10
//~ UNCHECKED violation borrow-liveness
use std::cell::{OnceCell::new as once_new, OnceCell::try_set as once_try_set, OnceCell::get as once_get};
fn main[al: Alloc, f: Free]() -> Int {
    let c = once_new<&Int>[al]();
    {
        let x = 5;
        match once_try_set<&Int>(&c, &x) { Ok(_) => (), Err(_) => () };
    };
    let r = match once_get<&Int>(&c) { Some(y) => **y, None => 0 };
    destroy[f] c;
    r
}
//| fn main() -> Int with Alloc {
//|     let c: OnceCell<&Int> = OnceCell::new();
//|     {
//|         let x = 5;
//|         match c.try_set(&x) { Ok(_) => (), Err(_) => () }
//|     }
//|     match c.get() { Some(y) => **y, None => 0 }
//| }
