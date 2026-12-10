// corpus.md §5.P.2 R-retire-glue-bound ❌ R-Bound
// `struct Blob … drop[a: Alloc] { a.alloc(1); … }` infers `alloc: tail`. A handler whose state holds a `Blob` destroys it in its `finally` with the `Alloc` it was installed with: `Refuse`'s `fallible` does not satisfy the bound (R-Bound at the `with` that supplies it). Unchecked, `Refuse` (a `shared` `fallible` allocator that aborts) aborts out of the glue (cleanup-escape monitor).
//~ ERROR R-Bound @11
//~ UNCHECKED violation cleanup-escape
effect K { tail op k() -> Unit; }
handler Refuse for Alloc shared { fallible alloc(l: Layout) { abort(()) } tail free(p: Mem[_]) { discard p } tail resize(p: &mut Mem[_], l: Layout) { () } }
struct Blob: destruct { n: Int } drop[a: Alloc] { alloc_raw<Int>[a](1usize); event("glue") }
handler Keep[a: Alloc](b: Blob) for K { tail k() { () } finally { let b = self.b; destroy b } }
fn main() -> Unit {
    with a = Refuse {
        with k = Keep[a](Blob { n: 1 }) { k.k() }
    }
}
