// corpus.md §5.K.14 A-owner-field-stored-free ✅ A struct's glue releasing a tracked-arena or pool field runs the stored values' glue, which frees their boxes through the `Free` of the boxes' region at the destroy site (trace `alloc, alloc, free, free`)

// Each stored `P` holds a heap box, so `H`'s glue needs `MyFree` for the releases of `t` and `p`, as it would for a box field of its own.
//~ OUTCOME value 1
//~ TRACE alloc, alloc, free, free
struct Q: forget { n: Int }
struct P: destruct { b: Box[heap] Q }
struct H: destruct { t: Tracked[P], p: Pool[P] }
handler MyFree[up: Free] for Free region up { tail free(p: Mem[_]) { event("free"); up.free(p) } }
handler MyAlloc[up: Alloc] for Alloc region up { fallible alloc(l: Layout) { event("alloc"); up.alloc(l) } tail free(p: Mem[_]) { event("free"); up.free(p) } tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) } }
fn main[al: Alloc, fr: Free]() -> Int {
    with f = MyFree[fr] {
        with a = MyAlloc[al] {
            let q1 = new[a] Q { n: 1 };
            let q2 = new[a] Q { n: 2 } on_abort { destroy q1 };
            let t = tracked_arena[al]();
            let x = alloc_ref(t, P { b: q1 });
            let p = pool[al]();
            let g = gen_new(p, P { b: q2 });
            let h = H { t: t, p: p };
            destroy h;
            1
        }
    }
}
