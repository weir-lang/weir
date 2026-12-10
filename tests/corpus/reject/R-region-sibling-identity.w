// corpus.md §5.O.3 R-region-sibling-identity ❌ R-Escape

// A region binder spelled like an earlier one of the same code unit gets a fresh identity even when the earlier one is out of scope (`fresh_region`), so the two sibling `let a = arena()` are distinct regions; and a block end rejects an owned local that outlives it whose type names a region bound there (`outlives_region`), so `t: Tracked[W[a]]` is R-Escape at the end of the first block. `destroy t` in the second block then uses `t`, whose type names the first `a`, ended with its block: R-Escape at the use, its binder found by identity (decision 257; R-DropRow before, for the `free⟨a⟩` nothing served) (§8.1). Region-liveness monitor.
//~ ERROR R-Escape @16
//~ ERROR R-Escape @19
//~ UNCHECKED violation region-liveness
struct P: forget { x: Int }
struct W: destruct { b: Box[home] P } drop { event("w") }
fn main[al: Alloc]() -> Int {
    let t = tracked_arena[al]();
    {
        let a = arena[al]();
        let w = with a { W { b: new[a.alloc] P { x: 1 } } };
        alloc_ref(t, w);
        ()
    };
    {
        let a = arena[al]();
        destroy t;
        ()
    };
    1
}
//| struct P: forget { x: Int }
//| struct W: destruct { b: Box[home] P } drop { event("w") }
//| fn main() -> Int {
//|     let t = tracked_arena();
//|     {
//|         let a = arena();
//|         let w = with a { W { b: new[a.alloc] P { x: 1 } } };
//|         alloc_ref(t, w);
//|         ()
//|     };
//|     {
//|         let a = arena();
//|         destroy t;
//|         ()
//|     };
//|     1
//| }
