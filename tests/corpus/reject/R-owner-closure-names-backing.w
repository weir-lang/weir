// corpus.md §5.E R-owner-closure-names-backing ❌ R-BoundSupply: a closure allocating through an arena over the root `Alloc` is passed to a function within `names only {} ground {halt}`
// The arena's backing is in view in `main`, so the closure charges nothing for it (R-Owner clause 7), and `bound_supply` handed a closure's backings only where the limit's names admit `Alloc`, leaving the atom to the callee's R-Residual, which a callee charges only for an owner out of view. The closure carries the backing whatever its atom: its atom and row are held at the call (R-BoundSupply clause 7, decision 5862).
//~ ERROR R-BoundSupply @9
//~ UNCHECKED violation effect-row
struct Voice: destruct { pitch: Int }
fn start(f: fn() -> Int) -> Int within names only {} ground {halt} { f() }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    with a { start(|| -> Int { let v = new[a.alloc] Voice { pitch: 440 }; let t = v.pitch; destroy v; t }) }
}
