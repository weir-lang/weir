// corpus.md §5.E R-rt-envelope-owner-backing ❌ R-BoundSupply: a closure allocating through an arena over the root `Alloc` is passed for a callback with envelope `realtime`, which a `realtime` function runs
// `run` is unlimited, so only R-Envelope holds the closure, which checked its residual and the capabilities it captures but not the backings it runs: the backing is in view, its row charged where the arena was made (R-Owner clause 7). `inner` admits `f` by its envelope, so `effect-row` fired inside it. The closure carries the backing (R-BoundSupply clause 7, decision 5862).
//~ ERROR R-BoundSupply @10
//~ UNCHECKED violation effect-row
struct Voice: destruct { pitch: Int }
fn inner(f: fn() -> Int within realtime) -> Int within realtime { f() }
fn run(f: fn() -> Int within realtime) -> Int { inner(f) }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    with a { run(|| -> Int { let v = new[a.alloc] Voice { pitch: 440 }; let t = v.pitch; destroy v; t }) }
}
