// corpus.md §5.K.42 A-glue-cap-home-shapes ✅ R-DropRow: a glue's `Free[home]` serves the region each field shape shows (a box, a variant payload, a nested homed or generic value, a pool handle), and its `Free[heap]` the heap, whatever `Free` is innermost
// (kills `src/interp/drop.rs:386:17: delete match arm Some(prelude::HEAP) in M<'a, 'p, 't>::drop_caps`, and in `M<'a, 'p, 't>::home_in`: `738:58: replace match guard r == HOME with true`, `739:80: replace match guard r == HOME with true|false`, `739:82: replace == with !=`, `742:51: replace match guard r == HOME with false`, `742:53: replace == with !=`, `744:13: delete match arm (Ty::Named(_, h, args), Value::Obj(o))`, `745:33: replace == with !=`, `751:26: replace == with !=`, `758:21: delete match arm ObjKind::Struct(s)`, `759:21: delete match arm ObjKind::Variant(e, var)`) Decision 552: each glue performs `free` on its `Free[home]` (and `C` frees its heap pointer through `Free[heap]`), so the trace names the instance chosen. `C` first runs with the arena's `Tag` innermost, so its `Free[heap]` must skip it; then `HeapTag` is innermost, so a struct whose home the run time cannot read takes it. `B` and `C` lead with a heap box and a heap pointer, which are not `home`; `Tw` leads with an `In3<Int>[heap]`, whose own `home` is the heap, not `Tw`'s. Since decision 637 a glue cannot perform `free` without a block an `alloc` returned, so the `f.free(0)` probes are gone and the trace no longer names the arena or pool instance chosen (boxes in an owner's region are reclaimed at release, performing nothing).
//~ OUTCOME value 1
//~ TRACE C, heap, A, B, heap, C, heap, E, F, G, Tw, heap, H
struct P: forget copy { x: Int }
enum Opt<X>: destruct { No, Yes(X) }
struct In: destruct { b: Box[home] P }
struct In2<X>: destruct { x: X }
struct In3<X>: destruct { b: Box[home] In2<X> }
struct A: destruct { b: Box[home] P } drop[f: Free[home]] { event("A") }
struct B: destruct { c: Box[heap] P, b: Box[home] P } drop[f: Free[home]] { event("B") }
struct C: destruct { q: Ptr[heap] P, b: Box[home] P } drop[f: Free[home], g: Free[heap]] { event("C"); unsafe { free_raw[g](self.q, 1usize) } }
struct E: destruct { w: In[home] } drop[f: Free[home]] { event("E") }
struct F: destruct { o: Opt<Box[home] P> } drop[f: Free[home]] { event("F") }
struct G: destruct { w: In2<Box[home] P> } drop[f: Free[home]] { event("G") }
struct Tw: destruct { pin: Opt<Box[home] P>, w: In3<Int>[heap], b: Box[home] P } drop[f: Free[home]] { event("Tw") }
struct H: destruct { g: Gen[home] P } drop[f: Free[home]] { event("H") }
handler Tag[up: Free] for Free region up { tail free(p: Mem[_]) { event("arena"); up.free(p) } }
handler PoolTag[up: Free] for Free region up { tail free(p: Mem[_]) { event("pool"); up.free(p) } }
handler HeapTag[up: Free] for Free region up { tail free(p: Mem[_]) { event("heap"); up.free(p) } }
fn main[al: Alloc, fr: Free]() -> Int {
    let a = arena[al]();
    let p = pool[al]();
    with a {
        with p {
            with h = HeapTag[fr] {
                with t = Tag[a.free] {
                    let c: C[a] = unsafe { C { q: alloc_raw<P>[al](1usize), b: new[a.alloc] P { x: 1 } } };
                    destroy c;
                };
                with pt = PoolTag[p.free] {
                    with t = Tag[a.free] {
                        with h = HeapTag[fr] {
                            let s: A[a] = A { b: new[a.alloc] P { x: 1 } };
                            destroy s;
                            let s: B[a] = B { c: new[al] P { x: 1 }, b: new[a.alloc] P { x: 1 } };
                            destroy s;
                            let c: C[a] = unsafe { C { q: alloc_raw<P>[al](1usize), b: new[a.alloc] P { x: 1 } } };
                            destroy c;
                            let s: E[a] = E { w: In { b: new[a.alloc] P { x: 1 } } };
                            destroy s;
                            let s: F[a] = F { o: Yes<Box[a] P>(new[a.alloc] P { x: 1 }) };
                            destroy s;
                            let w: In2<Box[a] P> = In2<Box[a] P> { x: new[a.alloc] P { x: 1 } };
                            let s: G[a] = G { w: w };
                            destroy s;
                            let s: Tw[a] = Tw { pin: No<Box[a] P>, w: In3<Int> { b: new[al] In2<Int> { x: 1 } }, b: new[a.alloc] P { x: 1 } };
                            destroy s;
                            let s: H[p] = H { g: gen_new(p, P { x: 1 }) };
                            destroy s;
                            1
                        }
                    }
                }
            }
        }
    };
    destroy p;
    1
}
