// corpus.md §5.K.203 R-envelope-owner-backing-unseen ❌ R-BoundSupply clause 4: a closure allocating through an arena `f` was handed meets an envelope admitting `Alloc`, in a function no limit holds
// (kills `src/check/calls.rs:3097:43: delete ! in Checker<'p>::envelope_backings`; decision 6320) The arena's backing is the caller's, out of `f`'s view, so only a limit on `f` by `heapy` would charge it where `f` is called; `f` has none. The mutant reported the unseen owner only where `f` was limited, and accepted this. A-envelope-owner-backing-in-view is the neighbour whose backing is in view. Static only.
//~ ERROR R-BoundSupply @9
// --- shared setup ---
struct Voice: destruct { pitch: Int }
limit heapy = names any ground {heap, block, halt};
fn run(f: fn() -> Int within heapy) -> Int { f() }
fn f(a: Arena) -> Int {
    with a { run(|| -> Int { let v = new[a.alloc] Voice { pitch: 440 }; let t = v.pitch; destroy v; t }) }
}
fn main[al: Alloc]() -> Int { f(arena[al]()) }
