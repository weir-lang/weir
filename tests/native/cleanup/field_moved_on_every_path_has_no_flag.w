// Where every path agrees, moved or not, the glue has no flag: it tests nothing and stores no
// `Bool`.
// Replaces tests/native/cleanup.rs `field_moved_on_every_path_has_no_flag`.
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
struct S: destruct { a: L } drop { event("held") }
            fn main() -> Int { let s = S { a: L { n: "a" } }; destroy s; 1 }

//> outcome: value 1
//> trace: held, a
