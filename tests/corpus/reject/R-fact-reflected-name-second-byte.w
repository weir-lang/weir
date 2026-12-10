// corpus.md §5.W.1 R-fact-reflected-name-second-byte ❌ R-EntryFact: a reflected name is known only to be non-empty, `0 < len`, so its second byte is unproved whatever names the type declares; run unchecked, `Lone`'s one-letter variant `A` has no byte 1 and the `fact` monitor stops the read
// The body of a field loop is checked once, over an abstract variant (W-FieldLoop): no variant's own length is a fact there, so `byte_at(name, 1usize)` needs `1 < name.len`, which `0 < name.len` does not entail.
//~ ERROR R-EntryFact @9
//~ UNCHECKED violation fact
enum Lone: forget { A }
fn second(c: u8) -> usize {
    comptime for v in variants<Lone>() {
        let name = str_bytes(v.name);
        if byte_at(name, 1usize) == c { return v.index } else { () }
    };
    9usize
}
fn main() -> Int { if second(65u8) == 0usize { 1 } else { 0 } }
