// An unwind and an exit run what they cross innermost first: an arena bound inside a guarded
// expression goes back before the guard runs, an evaluated operand's between the guards around it,
// and one bound in a reflected literal's field before the fields evaluated.
// Replaces tests/native/cleanup.rs `unwind_leaves_scopes_innermost_first`.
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

fn two(a: Arena, u: Unit) -> Unit { () }
            fn main[al: Alloc]() -> Int { with b1 = Bk[al]("bound") { with b2 = Bk[al]("operand") { with h = H {
                let s = arena[b1](); let q = alloc_ref(s, Q { x: 1 });
                let t = arena[b2](); let p = alloc_ref(t, Q { x: 1 });
                two(t, h.r() on_abort { event("inner") }) on_abort { event("outer") } } } }; 1 }

//> outcome: value 1
//> trace: inner, operand, outer, bound
