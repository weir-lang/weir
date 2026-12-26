// Sub-word fields at sub-word offsets, in a local, a box, a nested struct and a boxed enum variant:
// -O0 and -O2 agree with the interpreter.
// Replaces tests/native.rs `sub_word_field_alignment_differential`.
struct Inner: forget copy { tag: u8, w: u16, v: i32 }
struct Mixed: forget copy { a: i32, b: i32, c: u8, d: u16, e: Bool, n: Inner, z: i64 }
enum Wrap: forget copy { One(Inner, u8), Two(u8, u16) }
struct Holder: forget { k: u16, w: Wrap }
fn total(m: &Mixed) -> i64 {
    let s = from<i32, i64>(m.a) +% from<i32, i64>(m.b) +% from<u8, i64>(m.c) +% from<u16, i64>(m.d);
    let t = from<u8, i64>(m.n.tag) +% from<u16, i64>(m.n.w) +% from<i32, i64>(m.n.v);
    if m.e { s +% t +% m.z } else { s -% t +% m.z }
}
fn main[al: Alloc]() -> i64 {
    let m = Mixed { a: 1i32, b: 2i32, c: 3u8, d: 4u16, e: true, n: Inner { tag: 5u8, w: 6u16, v: 7i32 }, z: 100i64 };
    m.b = m.b +% 10i32;
    m.d = m.d +% 20u16;
    m.n.w = m.n.w +% 30u16;
    let ar = arena[al]();
    let r = with ar {
        let b = new[ar.alloc] Mixed { a: m.a, b: m.b, c: m.c, d: m.d, e: m.e, n: m.n, z: m.z };
        b.c = b.c +% 40u8;
        b.n.v = b.n.v +% 50i32;
        b.e = false;
        let h = new[ar.alloc] Holder { k: 9u16, w: if coin() { One(b.n, 11u8) } else { Two(12u8, 13u16) } };
        h.k = h.k +% 1u16;
        let x = match &h.w {
            One(q, t) => from<u8, i64>(q.tag) +% from<u16, i64>(q.w) +% from<i32, i64>(q.v) +% from<u8, i64>(*t),
            Two(p, q) => from<u8, i64>(*p) +% from<u16, i64>(*q)
        };
        let y = total(&*b) +% x +% from<u16, i64>(h.k);
        destroy b;
        destroy h;
        y
    };
    total(&m) +% r
}

//> outcome: value 305
//> trace:
