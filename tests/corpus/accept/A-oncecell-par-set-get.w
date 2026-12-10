// corpus.md §5.W.19 A-oncecell-par-set-get ✅ R-UnsafeScope: one `par` branch sets a `OnceCell` while the other reads it; the setter's `Release` store of the state orders its slot write before a read that loads the state with `Acquire`, so the data-race monitor sees no race, and the reader sees nothing yet or the whole value
// Every path ends in value 42: either the reader ran first (None, it stores 42 itself) or after the publication.
//~ OUTCOME value 42
//~ EVERY value 42
use std::cell::{OnceCell::new as once_new, OnceCell::set as once_set, OnceCell::get as once_get};
effect E { tail op run() -> Int; }
handler C[th: Threads, al: Alloc, f: Free, p: Panic] for E shared cross {
    tail run() {
        let c = once_new<Int>[al]();
        let out = atomic(0);
        par[th] i in 0..2 {
            if i == 0 {
                once_set<Int>[p](&c, 42)
            } else {
                match once_get<Int>(&c) {
                    Some(x) => atomic_store(&out, *x, SeqCst),
                    None => atomic_store(&out, 42, SeqCst),
                }
            }
        };
        destroy[f] c;
        atomic_load(&out, SeqCst)
    }
}
fn main[th: Threads, al: Alloc, f: Free, p: Panic]() -> Int { with c = C[th, al, f, p] { c.run() } }
//| effect E { fn run() -> Int; }
//| handler C: shared cross for E with th: Threads, Alloc, Panic {
//|     fn run() {
//|         let c = OnceCell::new();
//|         let out = atomic(0);
//|         par[th] i in 0..2 {
//|             if i == 0 {
//|                 c.set(42)
//|             } else {
//|                 match c.get() {
//|                     Some(x) => out.store(*x, SeqCst),
//|                     None => out.store(42, SeqCst),
//|                 }
//|             }
//|         }
//|         out.load(SeqCst)
//|     }
//| }
//| fn main() -> Int with Threads, Alloc, Panic { with C { run() } }
