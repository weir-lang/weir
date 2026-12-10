// corpus.md §5.W.1 R-fact-name-unknown-length ❌ R-EntryFact: only a reflected name, or `str_bytes` of one, is known non-empty, not a call's result handed a name, so byte 0 of `empty(v.name)` is unproved. Run unchecked, `empty` returns `""` and the `fact` monitor stops the read
// The fact `0 < len` is a property of the name (W-FieldLoop clause 1), not of every `Str` computed from one: `empty(v.name)` returns `""` though its argument is a name, whether its bytes are bound by `let` or indexed in place.
//~ ERROR R-EntryFact @12
//~ ERROR R-EntryFact @13
//~ UNCHECKED violation fact
enum Lone: forget { A }
fn empty(s: Str) -> Str { "" }
fn initial() -> u8 {
    comptime for v in variants<Lone>() {
        let e = empty(v.name);
        let b = str_bytes(e);
        let x = byte_at(b, 0usize);
        return bit_or(x, byte_at(str_bytes(empty(v.name)), 0usize))
    };
    0u8
}
fn main() -> Int { if initial() == 65u8 { 1 } else { 0 } }
