// A `&Slice u8` `const` is a static view of a read-only byte string (`frozen_value`'s view arm,
// decision 8931), alone and as a struct field.
// Replaces tests/native.rs `const_byte_view_differential`.
struct Tag: forget copy { name: &Slice u8, n: u8 }
const MAGIC: &Slice u8 = b"wasm";
const T: Tag = Tag { name: b"ab", n: 3u8 };
fn byte(b: &Slice u8, i: usize) -> Int { match byte_get(b, i) { Some(v) => from<u8, Int>(v), None => 0 } }
fn main() -> Int {
    let t = T;
    wrap<usize, Int>(bytes_len(MAGIC)) +% byte(MAGIC, 1usize) +% byte(t.name, 0usize) +% from<u8, Int>(t.n)
}

//> outcome: value 201
//> trace:
