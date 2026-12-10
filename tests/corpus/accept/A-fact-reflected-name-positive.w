// corpus.md §5.W.1 A-fact-reflected-name-positive ✅ R-OverflowFact: a reflected name is an identifier, never empty, so a `let` of it or of its bytes knows `0 < len` and the proved `byte_at(name, 0usize)` needs no `Panic`, for a variant's, a field's and a type's name

// A field loop's body is checked once, over an abstract variant or field, so the fact is the one every name shares, `0 < len` (W-FieldLoop clause 1), not one name's length. `str_bytes` carries it as it carries a literal's length. `colour_index(103u8)` matches `Green`'s `G` once lowered (index 2), `field_index(121u8)` the field `yy` (index 1), and `Pt`'s type name starts with `P` (80): value 2 + 10 + 80.
//~ OUTCOME value 92
enum Colour: forget { Red, Orange, Green }
struct Pt: forget { x: Int, yy: Int }
fn colour_index(c: u8) -> usize {
    comptime for v in variants<Colour>() {
        let name = str_bytes(v.name);
        if bit_or(byte_at(name, 0usize), 32u8) == c { return v.index } else { () }
    };
    9usize
}
fn field_index(c: u8) -> usize {
    comptime for f in fields<Pt>() {
        let name = f.name;
        if byte_at(str_bytes(name), 0usize) == c { return f.index } else { () }
    };
    9usize
}
fn type_initial() -> u8 {
    let t = str_bytes(type_name<Pt>());
    byte_at(t, 0usize)
}
fn main() -> Int {
    let a = if colour_index(103u8) == 2usize { 2 } else { 0 };
    let b = if field_index(121u8) == 1usize { 10 } else { 0 };
    let c = if type_initial() == 80u8 { 80 } else { 0 };
    a +% b +% c
}
