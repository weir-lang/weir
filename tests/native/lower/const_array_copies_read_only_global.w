// An array `const` is a copy of one read-only global holding it: its bytes laid out as the value's
// layout holds them, a `Str` element or a view's data the address of its own global.
// Replaces tests/native.rs `const_array_copies_read_only_global_differential`.
struct Key: forget copy { name: &Slice u8, id: i16 }
struct Mix: forget copy { b: Bool, c: char, f: f32, d: f64, s: i8, u: u16, w: Unit }
enum Cell: forget copy { Empty, Wall(u8), Door(Key, i32) }
const KEYS: Array[2] Key = [Key { name: b"ab", id: 0i16 -% 3i16 }, Key { name: str_bytes("xyz"), id: 7i16 }];
const MIX: Array[2] Mix = [
    Mix { b: true, c: 'é', f: 1.5f32, d: 2.25, s: 0i8 -% 5i8, u: 65535u16, w: () },
    Mix { b: false, c: 'z', f: 0.25f32, d: 8.0, s: 127i8, u: 2u16, w: () },
];
const CELLS: Array[3] Cell = [Empty, Wall(9u8), Door(Key { name: b"door", id: 2i16 }, 0i32 -% 40i32)];
const OPTS: Array[3] Option<u8> = [None<u8>, Some<u8>(4u8), Some<u8>(250u8)];
const GRID: Array[2] Array[2] Str = [["a", "bb"], ["ccc", "dddd"]];
const BS: Array[2] Array[3] u8 = [{ let b = array_repeat(0u8, 3usize); byte_put(array_view_mut(&mut b), 2usize, 5u8); b }, array_repeat(0u8, 3usize)];
fn byte(b: &Slice u8, i: usize) -> Int { match byte_get(b, i) { Some(v) => from<u8, Int>(v), None => 0 } }
fn main() -> Int {
    let n: Int = 0;
    let ks = KEYS;
    for i in 0usize..2usize {
        let k = array_get(&ks, i);
        n = n +% wrap<usize, Int>(bytes_len(k.name)) +% byte(k.name, 1usize) +% from<i16, Int>(k.id)
    };
    let ms = MIX;
    for i in 0usize..2usize {
        let m = array_get(&ms, i);
        let fb = if m.b { 1 } else { 0 };
        n = n +% fb +% from<char, Int>(m.c) +% from<i8, Int>(m.s) +% from<u16, Int>(m.u);
        n = n +% (if m.f < 1.0f32 { 100 } else { 200 }) +% (if m.d < 4.0 { 1000 } else { 2000 })
    };
    let cs = CELLS;
    for i in 0usize..3usize {
        n = n +% match array_get(&cs, i) { Empty => 1, Wall(x) => from<u8, Int>(x), Door(k, d) => byte(k.name, 3usize) +% from<i32, Int>(d) }
    };
    let os = OPTS;
    for i in 0usize..3usize {
        n = n +% match array_get(&os, i) { None => 3, Some(v) => from<u8, Int>(v) }
    };
    let g = GRID;
    let row = array_get(&g, 1usize);
    n = n +% wrap<usize, Int>(str_len(array_get(&row, 1usize)));
    let bs = BS;
    let b0 = array_get(&bs, 0usize);
    n +% byte(array_view(&b0), 2usize)
}

//> outcome: value 69893
//> trace:
