// corpus.md §5.W.18 R-dyn-call-reads-region ❌ R-RegionRef: drop glue calls a `dyn` box with a `Ref[home]`, whose body reads a peer
// A call of a box reads only its type, so it reads every region its arguments reach through a handle, as a perform does (R-Dyn clause 8, decision 736): `Notify`'s glue performs `get⟨t⟩`, and `alloc_ref` into the tracked arena is R-RegionRef. Before, the call took no region read from the body, the program was accepted, and releasing `t` read `b` after its destructor ran.
//~ ERROR R-RegionRef @12
//~ UNCHECKED violation object-liveness
struct Leaf: destruct { name: Str } drop { event("leaf") }
struct Notify: destruct { target: Ref[home] Leaf, f: Box[home] dyn fn(Ref[home] Leaf) -> Unit } drop { let g = &self.f; g(self.target) }
fn main[al: Alloc]() -> Unit {
    let t = tracked_arena[al]();
    with t {
        let a = alloc_ref(t, Leaf { name: "a" });
        let f = dyn[t.alloc] |x: Ref[t] Leaf| -> Unit { event(x.name) };
        let n = alloc_ref(t, Notify { target: a, f: f });
        let b = alloc_ref(t, Leaf { name: "b" });
        n.target = b;
    };
    destroy t
}
