// corpus.md §5.J A-bound-root-main-fixedbuffer ✅ `main` runs within `realtime` installs `FixedBuffer` over a local buffer and allocates through it
// The root supplies only `p: Process`, whose row `{halt}` `realtime` admits (R-BoundSupply, the root as supplier); the allocator is made inside `main`, so its ctor row `{Process}` is the body's residual (R-Residual clause 1), and no allocation reaches the root heap. Value 7.
//~ OUTCOME value 7
use std::alloc::{FixedBuffer};
struct Voice: forget { id: Int }
fn main[p: Process]() -> Int within realtime {
    let buf = array_repeat(0u8, 24usize);
    with pool = FixedBuffer[p](array_view_mut(&mut buf), 0usize) {
        let a = new[pool] Voice { id: 7 };
        let n = a.id;
        forget a;
        n
    }
}
//| fn main() -> Int within realtime with Process { let buf = [0u8; 24]; with pool = FixedBuffer(&mut buf, 0) { … } }
