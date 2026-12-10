// corpus.md §5.Z.1 R-event-int ❌ W-Type: `event` of an `Int`: it takes a `Str` or a borrow of bytes (decision 4509)
// Static only; unchecked, the run refuses the operand as ill-formed.
//~ ERROR W-Type @6
//~ UNCHECKED ill-formed
fn main() -> Int {
    event(1);
    0
}
