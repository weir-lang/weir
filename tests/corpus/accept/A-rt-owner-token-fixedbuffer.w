// corpus.md §5.E A-rt-owner-token-fixedbuffer ✅ an arena's `alloc` over a `FixedBuffer` is supplied to a `realtime` function, directly and inside a `within realtime` block
// Neighbour of R-rt-owner-token-root and R-rt-within-owner-backing: the arena's clause row is its backing's atom and row, `{Alloc, Process}`, which `realtime` admits (R-BoundSupply clause 3, decision 5860).
//~ OUTCOME value 880
use std::alloc::{FixedBuffer};
struct Voice: destruct { pitch: Int }
fn start[al: Alloc]() -> Int within realtime {
    let v = new[al] Voice { pitch: 440 };
    let t = v.pitch;
    destroy v;
    t
}
fn main[pr: Process]() -> Int {
    let buf = array_repeat(0u8, 4096usize);
    with fb = FixedBuffer[pr](array_view_mut(&mut buf), 0usize) {
        let a = arena[fb]();
        let x = with a { start[a.alloc]() };
        let y = with a { within realtime { let v = new[a.alloc] Voice { pitch: 440 }; let t = v.pitch; destroy v; t } };
        x +% y
    }
}
//| fn start() -> Int within realtime with Alloc {
//|     let v = new Voice { pitch: 440 };
//|     v.pitch
//| }
//|
//| fn main() -> Int with Process {
//|     let buf = [0u8; 4096];
//|     with fb = FixedBuffer(&mut buf, 0) {
//|         let a = arena();
//|         with a { start() }
//|     }
//| }
