// corpus.md §5.E R-rt-within-handed-owner ❌ R-BoundSupply: a `within realtime` block allocates through an arena its unlimited function was handed
// The block runs the backing `main` chose, which `f` does not see: only `f` itself within `realtime` would have its callers hold it (R-BoundSupply clause 4, decision 5861).
//~ ERROR R-BoundSupply @7
//~ UNCHECKED violation effect-row
struct Voice: destruct { pitch: Int }
fn f(s: Arena) -> Int {
    with s { within realtime { let v = new[s.alloc] Voice { pitch: 440 }; let t = v.pitch; destroy v; t } }
}
fn main[al: Alloc]() -> Int { f(arena[al]()) }
