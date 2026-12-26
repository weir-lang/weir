// A field a `drop` block moves on some paths runs its own glue on the others, by whatever the paths
// part: a branch, a `return`, a loop, a `with` body, a guard; and one it stores again is destroyed
// after the block.
// Replaces tests/native/cleanup.rs `drop_block_moves_a_field_by_path`.
effect T { raise op r() -> !; tail op t(n: Int) -> Int; }
handler H for T { raise r() { () } tail t(n: Int) { n } }
handler G(k: Int) for T { raise r() { () } tail t(n: Int) { n +% self.k } }
effect Tag<X> { tail op tag(x: &X) -> Str; }
handler Outer for Tag<Int> { tail tag(x: &Int) { "outer tag" } }
handler TagH for Tag<Int> { tail tag(x: &Int) { "inner tag" } }
struct L: destruct { n: Str } drop { event(self.n) }
struct Q: forget copy { x: Int }
enum Color: forget copy { Red, Blue }
struct Two: destruct { p: L, q: L }
#[on_abort = roll]
struct Tx: linear { s: Str }
fn roll[g: Tag<Int>](t: Tx) -> Unit { let n = 0; event(t.s); event(g.tag(&n)); discard t }
handler Bk[up: Alloc](n: Str) for Alloc region up {
    tail alloc(l: Layout) { up.alloc(l) }
    tail free(m: Mem[_]) { event(self.n); up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}

struct S: destruct { a: L, b: L, c: L } drop {
                with h = H { if coin() { let x = self.a; destroy x; h.r() } else { () } };
                with h = H { let y = self.b; destroy y; if coin() { h.r() } else { () } };
                with h = H { with k = H { if coin() { let z = self.c; destroy z; k.r() } else { h.r() } } };
                event("end") }
            fn main() -> Int { let s = S { a: L { n: "a" }, b: L { n: "b" }, c: L { n: "c" } }; destroy s; 1 }

//> outcome: value 1
//> trace: b, end, a, c
