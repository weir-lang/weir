// The canonical guard of `x` consumes the `x` of its scope, with the capability its consumer takes
// there: the installed `Tag<Int>`, not the one the guarded expression's `canon` binds.
// Replaces tests/native/cleanup.rs `canonical_guard_is_a_call_in_its_own_scope`.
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

canon Tag<Int> = TagH;
        fn main() -> Int { with g = Outer { with a = H { let x = Tx { s: "outer" };
            { let x = Tx { s: "inner" }; with k = canon Tag<Int> { a.r() } on_abort x } on_abort x } }; 1 }

//> outcome: value 1
//> trace: inner, outer tag, outer, outer tag
