// corpus.md §5.W.1 A-fact-reflected-name-in-place ✅ R-EntryFact: an index written straight off a reflected name's bytes, `byte_at(str_bytes(v.name), 0usize)`, is proved with no `let`, as a `let` of them is (A-fact-reflected-name-positive), for a variant's and a type's name

// At the call the entry fact `i < b.len` reads `b`'s length from its argument; for `str_bytes` of a reflected name, which no evaluation changes, that length is at least 1 (W-FieldLoop clause 1). `colour_index(103u8)` matches `Green` (index 2) and `Pt`'s name starts with `P` (80): value 82.
//~ OUTCOME value 82
enum Colour: forget { Red, Orange, Green }
struct Pt: forget { x: Int }
fn colour_index(c: u8) -> usize {
    comptime for v in variants<Colour>() {
        if bit_or(byte_at(str_bytes(v.name), 0usize), 32u8) == c { return v.index } else { () }
    };
    9usize
}
fn main() -> Int {
    let a = if colour_index(103u8) == 2usize { 2 } else { 0 };
    let c = if byte_at(str_bytes(type_name<Pt>()), 0usize) == 80u8 { 80 } else { 0 };
    a +% c
}
