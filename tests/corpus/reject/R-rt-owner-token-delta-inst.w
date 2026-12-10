// corpus.md §5.E R-rt-owner-token-delta-inst ❌ R-BoundSupply: a handler given an arena's `alloc` over the root `Alloc` is supplied to a `realtime` function
// `h`'s clause row holds each Δ_inst capability's atom with its clause row (R-BoundSupply clause 3), and `a.alloc`'s now holds its backing's (clause 7, decision 5860): `{Alloc, heap, block, halt}`.
//~ ERROR R-BoundSupply @11
//~ UNCHECKED violation effect-row
effect Mk { tail op mk() -> Int; }
struct Voice: destruct { pitch: Int }
handler H[al: Alloc]() for Mk { tail mk() { let v = new[al] Voice { pitch: 440 }; let t = v.pitch; destroy v; t } }
fn start[m: Mk]() -> Int within realtime { m.mk() }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    with a { with h = H[a.alloc]() { start[h]() } }
}
