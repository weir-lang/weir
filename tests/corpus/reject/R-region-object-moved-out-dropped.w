// corpus.md §5.K.42 R-region-object-moved-out-dropped ❌ W-Move: `*r` moves an arena object out of its reference, and `b` is read after it moved; unchecked, dropping the moved value ends nothing the arena holds, so `r.n` still reads it and the run stops at `b.n` (object liveness)
// (kills `src/interp/drop.rs:643:20: replace && with || in M<'a, 'p, 't>::inline`) Decision 569: only inline storage (in no region and not a box) ends with a value; an object `alloc_ref` placed in `a` is the arena's until it is released. The mutant takes it for inline storage and ends it with `x`, so `r.n` is a borrow-liveness violation first. Only an ill-typed move reaches a region object as a value.
//~ ERROR W-Move @11
//~ ERROR W-Move @16
//~ UNCHECKED violation object-liveness
struct Big: forget { n: Int }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let r = alloc_ref(a, Big { n: 5 });
    {
        let x = *r;
    };
    let k = r.n;
    let b = Big { n: k };
    let c = b;
    b.n
}
