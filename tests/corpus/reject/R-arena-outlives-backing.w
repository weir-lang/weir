// corpus.md §5.K.4 R-arena-outlives-backing ❌ R-Escape
// The owner `s` leaves the `with` of its backing `al` (decision 641): it depends on `al`'s instance (R-Owner clause 5), so the `with`'s value cannot hold it, and `s.alloc` would perform on an inactive handler. Ambient monitor.
//~ ERROR R-Escape @12
//~ ERROR R-Escape @13
//~ ERROR R-Escape @14
//~ UNCHECKED violation ambient
use std::alloc::{FixedBuffer};
struct V: forget { x: Int }
fn work[a: Alloc](n: Int) -> Int { let v = new[a] V { x: n }; let r = v.x; forget v; r }
fn main[p: Process]() -> Int {
    let buf = array_repeat(0u8, 4096);
    let s = with al = FixedBuffer[p](array_view_mut(&mut buf), 0usize) { arena[al]() };
    with s { work[s.alloc](5) }
}
