// corpus.md §5.K.203 A-envelope-owner-backing-in-view ✅ R-BoundSupply clause 7: a closure allocating through an arena whose backing is in view meets an envelope that admits `Alloc` and the backing's row, in code no limit holds
// (kills `src/check/calls.rs:3097:40: replace && with || in Checker<'p>::envelope_backings`; decision 6261) R-rt-envelope-owner-backing's accepted neighbour: the envelope `heapy` admits the root `Alloc`'s atom and clause row `{heap, block, halt}`, so the backing the closure runs is within it; the backing is `main`'s, in view, so nothing is out of view for a limit on `main` to hold. Value 440.
//~ OUTCOME value 440
struct Voice: destruct { pitch: Int }
limit heapy = names any ground {heap, block, halt};
fn run(f: fn() -> Int within heapy) -> Int { f() }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    with a { run(|| -> Int { let v = new[a.alloc] Voice { pitch: 440 }; let t = v.pitch; destroy v; t }) }
}
