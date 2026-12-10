// corpus.md §5.W.19 A-oncecell-get-before-set ✅ R-UnsafeScope: `once_get` before any set answers None; `once_try_set` on a set cell hands its value back as `Err(v)`; a cell never set frees its slot and destroys nothing
// 10 (None) + 5 (the set value) + 7 (handed back).
//~ OUTCOME value 22
use std::cell::{OnceCell::new as once_new, OnceCell::try_set as once_try_set, OnceCell::get as once_get};
fn main[al: Alloc, f: Free]() -> Int {
    let c = once_new<Int>[al]();
    let a = match once_get<Int>(&c) { Some(x) => *x, None => 10 };
    let s = match once_try_set<Int>(&c, 5) { Ok(_) => 0, Err(v) => 1000 +% v };
    let b = match once_get<Int>(&c) { Some(x) => *x, None => 100 };
    let d = match once_try_set<Int>(&c, 7) { Ok(_) => 1000, Err(v) => v };
    let e = once_new<Int>[al]();
    destroy[f] e;
    destroy[f] c;
    a +% s +% b +% d
}
