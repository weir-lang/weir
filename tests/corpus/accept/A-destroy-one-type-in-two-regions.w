// corpus.md §5.K.208 A-destroy-one-type-in-two-regions ✅ R-DropRow clause 9: one `destroy` of a value holding an `Nd` in an arena and then an `Nd` in the heap frees the heap's box too (value 0)
// Trace `free`. Native collected the glue's `Free`s once per type, its regions aside, so the second `Nd`'s box was never freed (decision 16693).
//~ OUTCOME value 0
//~ TRACE free
struct Two<A, B>: destruct { a: A, b: B }
struct Nd: destruct { b: Box[home] Int, k: Int }
handler Tr[up: Alloc] for Alloc region up {
    tail alloc(l: Layout) { up.alloc(l) }
    tail free(m: Mem[_]) { event("free"); up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
fn main[al: Alloc]() -> Int {
    let r = arena[al]();
    with t = Tr[al] {
        with r {
            let x = Two<Nd[r], Nd[heap]> { a: Nd { b: new[r.alloc] (1), k: 1 }, b: Nd { b: new[t] (2), k: 1 } };
            destroy[t, r.alloc] x
        }
    };
    destroy r;
    0
}
