// corpus.md §5.K.53 R-mutex-arena-released-after-backing ❌ R-Escape: a `Mutex` holding an arena owner is released at its scope end through a backing whose `with` has ended
// `m: Mutex[Arena]` holds its arena's owner (`home_owner` through the `Mutex`), released at `main`'s end through `al`, whose `with` has ended (R-Owner clause 5). (kills `delete match arm Ty::Mutex(t) in Index<'p>::home_owner`)
//~ ERROR R-Escape @8
//~ ERROR R-Escape @10
use std::alloc::{FixedBuffer};
fn main[p: Process]() -> Int {
    let buf = array_repeat(0u8, 4096);
    let m = with al = FixedBuffer[p](array_view_mut(&mut buf), 0usize) { mutex(arena[al]()) };
    0
}
