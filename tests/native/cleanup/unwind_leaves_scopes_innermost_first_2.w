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

effect Mk<X> { tail op mk() -> X; }
            handler MkL for Mk<L> { tail mk() { L { n: "field" } } }
            canon Mk<L> = MkL;
            fn build<A: reflect struct(Mk)>[bk: Alloc](stop: Bool) -> Option<A> {
                Some<A>(A { [f]: {
                    let s = arena[bk](); let q = alloc_ref(s, Q { x: 1 });
                    if stop { if f.index == 1usize { return None<A> } else { () } } else { () };
                    with h = canon Mk<f> { h.mk() } } }) }
            fn main[al: Alloc]() -> Int { with bk = Bk[al]("free") { match build<Two>[bk](coin()) { Some(t) => { destroy t; 1 }, None => 0 } } }

//> outcome: value 1
//> trace: free, free, field, field
