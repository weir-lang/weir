// corpus.md §5.W.19 R-oncecell-rc-par ❌ R-Par: `OnceCell<T>` is portable only when `T` is (`unsafe portable(T)`), so a cell of `Rc`s is not shared by `par` branches: one sets it while the other clones the `Rc` it reads
// Unchecked, the reader touches an `Rc` made on the other thread: the migration monitor reports it.
//~ ERROR R-Par @10
//~ UNCHECKED violation migration
use std::cell::{OnceCell::new as once_new, OnceCell::try_set as once_try_set, OnceCell::get as once_get};
effect E { tail op run() -> Int; }
handler C[th: Threads, al: Alloc, f: Free] for E shared cross {
    tail run() {
        let c = once_new<Rc[_] Int>[al]();
        par[th] i in 0..2 {
            if i == 0 {
                match once_try_set<Rc[_] Int>(&c, rc[al](1)) { Ok(_) => (), Err(v) => destroy[f] v }
            } else {
                match once_get<Rc[_] Int>(&c) { Some(x) => { let y = rc_clone(x); destroy[f] y }, None => () }
            }
        };
        destroy[f] c;
        0
    }
}
fn main[th: Threads, al: Alloc, f: Free]() -> Int { with c = C[th, al, f] { c.run() } }
//| effect E { fn run() -> Int; }
//| handler C: shared cross for E with th: Threads, Alloc {
//|     fn run() {
//|         let c = OnceCell::new();
//|         par[th] i in 0..2 {
//|             if i == 0 {
//|                 match c.try_set(rc(1)) { Ok(_) => (), Err(v) => destroy v }
//|             } else {
//|                 match c.get() { Some(x) => { let y = rc_clone(x); destroy y }, None => () }
//|             }
//|         }
//|         destroy c;
//|         0
//|     }
//| }
//| fn main() -> Int with Threads, Alloc { with C { run() } }
