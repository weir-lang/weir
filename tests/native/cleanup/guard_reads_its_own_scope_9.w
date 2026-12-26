// A guard's names mean what they mean where it is written, whatever the guarded expression binds
// around the abort: a `let`, a loop's or `match`'s binder, a capability, a field binder.
// Replaces tests/native/cleanup.rs `guard_reads_its_own_scope`.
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

fn main() -> Int { let x = 1; let o = 0; with h = H { { let x = 2; (if coin() { h.r() } else { () }) on_abort { o = x }; o = x +% 10; let y = x; o = o +% y } on_abort { o = o *% 10 +% x } }; o }

//> outcome: value 14
//> trace:
