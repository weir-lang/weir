// corpus.md §5.W.1 R-fact-reflected-name-not-short ❌ R-EntryFact: a reflected name's length is known only from below, at least 1, so an entry fact asking it to be short, `b.len <= 1`, is unproved; run unchecked, `Red`'s three bytes fail it and the `fact` monitor stops the call
// The lower bound W-FieldLoop clause 1 gives an argument's `len` serves only an atom that needs the length large; it is no upper bound.
//~ ERROR R-EntryFact @9
//~ UNCHECKED violation fact
enum Colour: forget { Red }
fn one(b: &Slice u8) -> u8 requires b.len <= 1usize { 1u8 }
fn first() -> u8 {
    comptime for v in variants<Colour>() {
        return one(str_bytes(v.name))
    };
    0u8
}
fn main() -> Int { if first() == 1u8 { 1 } else { 0 } }
