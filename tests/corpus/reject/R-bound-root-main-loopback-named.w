// corpus.md §5.J R-bound-root-main-loopback-named ❌ R-BoundSupply: `main` within a named `limit soft = ground {}` uses the root `Loopback`
// A device effect declares no op, so its capability is one op of its own (decision 5760), which open names admit; the root `Loopback`'s row `{io, block}` is what `ground {}` excludes, held where the root supplies it. The limit is named, and the diagnostic says `soft`. Unchecked, `effect-row` fires at `disk_unsynced` (BoundHunt dv05).
//~ ERROR R-BoundSupply @6
//~ UNCHECKED violation effect-row
limit soft = ground {};
fn main[lb: Loopback]() -> Int within soft { disk_unsynced[lb](0 -% 1) }
