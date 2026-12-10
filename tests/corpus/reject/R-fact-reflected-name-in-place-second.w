// corpus.md §5.W.1 R-fact-reflected-name-in-place-second ❌ R-EntryFact: in place as after a `let`, a reflected name's bytes are known only to be non-empty, so `byte_at(str_bytes(v.name), 1usize)` is unproved; run unchecked, the one-letter variant `A` has no byte 1 and the `fact` monitor stops the read
// The argument's length is at least 1 (W-FieldLoop clause 1), which does not entail `1 < len`.
//~ ERROR R-EntryFact @8
//~ UNCHECKED violation fact
enum Lone: forget { A }
fn second(c: u8) -> usize {
    comptime for v in variants<Lone>() {
        if byte_at(str_bytes(v.name), 1usize) == c { return v.index } else { () }
    };
    9usize
}
fn main() -> Int { if second(65u8) == 0usize { 1 } else { 0 } }
