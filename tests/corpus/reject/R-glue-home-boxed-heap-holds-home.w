// corpus.md §5.K.42 R-glue-home-boxed-heap-holds-home ❌ R-Home, W-Move, W-Cap: a heap box field holding an arena box, a glue freeing a heap pointer through `Free[home]`, and `b` read after it moved; unchecked, the glue's `Free[home]` serves the arena the boxed value shows, which cannot free the heap pointer (ambient)
// (kills `src/interp/drop.rs:743:13: delete match arm (Ty::Boxed(_, t), Value::Obj(o)) in M<'a, 'p, 't>::home_in`) Decision 552: `home_of` looks through a box not in `home` (`d`) at what it holds, here an arena box, so `f` is the arena owner's `free` and `free_raw` of the heap pointer is an ambient violation. Without the arm `D`'s home is unknown, `f` is the first `Free` in scope (the heap's), the free succeeds, and the run stops later at `b.x` (object liveness). Only an R-Home-rejected field reaches the arm with a home to show: a box outside `home` holding a `home` type is that rule's error.
//~ ERROR W-Cap @10
//~ ERROR R-Home @14
//~ ERROR W-Move @19
//~ UNCHECKED violation ambient
struct P: forget { x: Int }
enum Opt<X>: destruct { No, Yes(X) }
struct In2<X>: destruct { x: X }
struct D: destruct { pin: Opt<Box[home] P>, d: Box[heap] In2<Box[home] P>, q: Ptr[heap] P } drop[f: Free[home]] { unsafe { free_raw[f](self.q, 1usize) } }
fn main[al: Alloc, fr: Free]() -> Int {
    let a = arena[al]();
    with a {
        let s: D[a] = unsafe { D { pin: No<Box[a] P>, d: new[al] In2<Box[a] P> { x: new[a.alloc] P { x: 2 } }, q: alloc_raw<P>[al](1usize) } };
        destroy s;
    };
    let b = P { x: 1 };
    let c = b;
    b.x
}
