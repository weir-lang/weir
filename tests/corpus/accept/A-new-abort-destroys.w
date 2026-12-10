// corpus.md §5.L.3 A-new-abort-destroys ✅ `new` owns the value it allocates for: an aborting allocation destroys it before the unwind leaves (`value ()`, trace `drop` on both paths)

// `new` evaluates its fields, then allocates; the allocator aborts on the `coin()` path. The evaluated `W` holding destruct `g` is `new`'s own operand, as a call's argument is its callee's, so the aborted allocation runs `W`'s glue, and `G`'s `drop`, where it aborts (R-Edge clause 2, decision 451). Until decision 451 the value was pending and unguardable, and this case was R-pending-new-abort (W-ExplicitDrop).
//~ OUTCOME value ()
//~ TRACE drop
//~ EVERY value ()
struct G: destruct { n: Int } drop { event("drop") }
struct W: destruct { g: G }
handler Pool[up: Alloc] for Alloc region up { fallible alloc(l: Layout) { if coin() { abort(()) } else { up.alloc(l) } } tail free(p: Mem[_]) { up.free(p) } tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) } }
fn main[alloc: Alloc]() -> Unit {
    with a = Pool[alloc] {
        let g = G { n: 1 };
        let b = new[a] W { g: g };
        destroy b
    }
}
//| handler Pool[up: Alloc] for Alloc in up { fallible alloc(l: Layout) { if coin() { abort(()) } else { up.alloc(l) } } fn free(p: Mem) { up.free(p) } fn resize(p: &mut Mem, l: Layout) { up.resize(p, l) } }
//| with a = Pool[alloc] { let g = G { n: 1 }; let b = new[a] W { g: g }; destroy b }
