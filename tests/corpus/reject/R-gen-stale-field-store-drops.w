// corpus.md §5.K.52 R-gen-stale-field-store-drops ❌ W-ExplicitDrop: a store of a needs-drop value into a node field overwrites the field's old value implicitly; a stale handle's check destroys the stored value, which is the store's own operand (decision 759)
// Unchecked, the stale `g` panics through `pn` at the field store, and the unwind destroys the stored `D` (trace `drop, drop, caught`, value 0). Until decision 759 that value was pending across the check, also W-ExplicitDrop here, the unchecked run ended `explicit-drop`, and the case killed `delete match arm ExprKind::Field(b, _) | ExprKind::ReflectField(b, _)` and `delete !` in `M::gen_guard` (src/interp/region.rs); every such store overwrites a needs-drop field, so no accepted program observes that destruction.
//~ ERROR W-ExplicitDrop @14
//~ UNCHECKED outcome
struct D: destruct { n: Int } drop { event("drop") }
struct H: destruct { d: D }
handler CatchPanic for Panic { raise panic(m: Str) { event("caught"); 0 } }
fn main[al: Alloc]() -> Int {
    let p = pool[al]();
    let r = with pn = CatchPanic {
        let g = gen_new(p, H { d: D { n: 1 } });
        let h = gen_free[pn](p, g);
        destroy h;
        (*[pn] g).d = D { n: 2 };
        1
    };
    destroy p;
    r
}
