// corpus.md §5.W.17 R-reflect-field-loop-raw-field ❌ R-Reflect: R-reflect-raw-field's `Buf` named directly by a `comptime for` domain
// Decision 3185 (kills `reflect.rs` `unreflectable` → `None`): a concrete domain is held to `reflect struct` with no traits (W-FieldLoop's domain, R-Reflect clause 2), which a raw-pointer field fails; the mutant admitted it. Static only: unchecked, the loop names the three fields (value 0).
//~ ERROR R-Reflect @6
use std::buf::{Buf};
fn main() -> Int {
    comptime for f in fields<Buf<Int>>() { event(f.name) };
    0
}
