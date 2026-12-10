// corpus.md §5.E R-rt-owner-token-nested ❌ R-BoundSupply: an arena over an arena over the root `Alloc` supplies its `alloc` to a `realtime` function
// `b`'s chunks come from `a`, whose chunks come from the root: `b`'s backings are the `Alloc` instances its value reaches, `al` among them (R-Owner clause 8), so `b.alloc`'s clause row holds `al`'s (R-BoundSupply clause 3, decision 5860).
//~ ERROR R-BoundSupply @16
//~ UNCHECKED violation effect-row
struct Voice: destruct { pitch: Int }
fn start[al: Alloc]() -> Int within realtime {
    let v = new[al] Voice { pitch: 440 };
    let t = v.pitch;
    destroy v;
    t
}
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    with a {
        let b = arena[a.alloc]();
        with b { start[b.alloc]() }
    }
}
