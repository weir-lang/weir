// corpus.md §5.K.207 R-explicit-drop-alloc-aborts-past-inner ❌ W-ExplicitDrop: `new[b]` runs a clause that allocates through `a`, whose `alloc` is `fallible`: the abort goes past the `with` of `b` and leaves `x`
// The op that aborts is two handlers away from the allocation.
//~ ERROR W-ExplicitDrop @19
//~ UNCHECKED violation explicit-drop
struct R: destruct { n: Int } drop { event("drop") }
handler U[up: Alloc](left: Int) for Alloc region up {
    fallible alloc(l: Layout) { if self.left > 0 { up.alloc(l) } else { abort(()) } }
    tail free(m: Mem[_]) { up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { () }
}
handler V[up: Alloc] for Alloc region up {
    fallible alloc(l: Layout) { up.alloc(l) }
    tail free(m: Mem[_]) { up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { () }
}
fn main[al: Alloc]() -> Int {
    with a = U[al](0) {
        let x = R { n: 1 };
        with b = V[a] { let y = new[b] R { n: 2 }; destroy y };
        destroy x
    };
    0
}
