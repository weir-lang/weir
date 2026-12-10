// corpus.md §5.K.90 A-glue-cap-home-ptr-first ✅ R-DropRow: a glue's `Alloc[home]` serves the struct's home, not the region of a `Ptr[heap]` field before the home-typed one (decision 775)
// (kills `src/interp/drop.rs:852:58: replace match guard r == HOME with true in M<'a, 'p, 't>::home_in`, which A-glue-cap-home-shapes' `C` no longer does: its glue's `Free[home]` frees nothing observable) The run reads `s`'s home off `b`, so the glue's allocation goes through `ATag` (the arena), not `HTag` (the heap). Value 1, trace `arena, R`.
//~ OUTCOME value 1
//~ TRACE arena, R
struct P: forget copy { x: Int }
struct R: destruct { q: Ptr[heap] P, b: Box[home] P } drop[g: Alloc[home], f: Free[heap]] { let n = new[g] P { x: 2 }; destroy n; event("R"); unsafe { free_raw[f](self.q, 1usize) } }
handler ATag[up: Alloc] for Alloc region up {
    tail alloc(l: Layout) { event("arena"); up.alloc(l) }
    tail free(m: Mem[_]) { up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
handler HTag[up: Alloc] for Alloc region up {
    tail alloc(l: Layout) { event("heap"); up.alloc(l) }
    tail free(m: Mem[_]) { up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    with a {
        let s: R[a] = unsafe { R { q: alloc_raw<P>[al](1usize), b: new[a.alloc] P { x: 1 } } };
        with h = HTag[al] {
            with t = ATag[a.alloc] {
                destroy s;
            }
        }
    };
    destroy a;
    1
}
