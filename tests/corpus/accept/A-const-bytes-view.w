// corpus.md §5.W.16 A-const-bytes-view ✅ W-Const: a `&Slice u8` `const`, alone and as a struct's field (decision 8931)
// A shared `&Slice u8` is frozen (W-Const clause 5): evaluation keeps the bytes it views, and each use is a static view of them that borrows nothing, as a byte string is (R-Bytes). `AMBIENT` is a byte string, whose length is a constant the proved `byte_at` reads (R-OverflowFact clause 2), `KEY.name` the bytes of a `Str`. Value: `AMBIENT`'s byte 0 (95, `_`) plus `KEY.name`'s length (5) and byte 4 (111, `o`) plus `KEY.id` (3): 214.
// --- shared setup ---
struct Key: forget copy { name: &Slice u8, id: Int }
// --- case ---
//~ OUTCOME value 214
const AMBIENT: &Slice u8 = b"_";
const KEY: Key = Key { name: str_bytes("hello"), id: 3 };
fn byte(b: &Slice u8, i: usize) -> Int {
    match byte_get(b, i) { Some(v) => from<u8, Int>(v), None => 0 }
}
fn main() -> Int {
    let k = KEY;
    from<u8, Int>(byte_at(AMBIENT, 0usize)) +% wrap<usize, Int>(bytes_len(k.name)) +% byte(k.name, 4usize) +% k.id
}
//| const AMBIENT: &[u8] = b"_";
//| const KEY: Key = Key { name: "hello".as_bytes(), id: 3 };
