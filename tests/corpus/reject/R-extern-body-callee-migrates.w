// corpus.md §5.P.2 R-extern-body-callee-migrates ❌ R-Migrate: its vehicle suspends on a `WorkStealing` that `main` installs (decision 13640).

// As R-extern-body-answer-migrates, through a function: the extern body holds an `Rc` across `hop()`, which may move the task (decision 311). Before, the body used `hop`'s optimistic summary, "never migrates".
//~ ERROR R-Migrate @9
//~ UNCHECKED violation migration
use std::alloc::{bump_alloc};
extern "C" fn sb(n: Int) -> Int { with mv = WorkStealing {
    let al_buf = array_repeat(0u8, 4096); with al = Bump(array_view_mut(&mut al_buf), 0usize) { let a = arena[al](); with a { let r = rc[a.alloc](5);
    hop[mv]();
    destroy r;
    n } }
} }
fn hop[mv: Io]() -> Unit { shield { mv.readable() } }
fn main() -> Int { sb(1) }
handler Bump(mut buf: &mut Slice u8, mut used: usize) for Alloc { tail alloc(l: Layout) { unsafe { mem_from_ptr(bump_alloc(bytes_storage(&mut *self.buf), &mut self.used, &l), l.size) } } tail free(p: Mem[_]) { discard p } tail resize(p: &mut Mem[_], l: Layout) { () } }
