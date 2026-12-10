// corpus.md §5.K.15 R-discard-linear-tracked-field ❌ R-Linear

// `discard` of a linear value whose field holds a tracked owner would leave that owner unreleased (`discard_abandons`). Unchecked, explicit-drop monitor. (kills `src/interp.rs:2136:20: replace match guard … with false`, `src/interp.rs:2136:42: replace == with !=`, `src/interp.rs:2137:24: delete !`) `discard` runs nothing: the tracked owner in the field would never be released (R-Linear).
//~ ERROR R-Linear @9
//~ UNCHECKED violation explicit-drop
struct L: linear { t: Tracked }
fn main[al: Alloc]() -> Int {
    let l = L { t: tracked_arena[al]() };
    discard l;
    1
}
//| let l = L { t: tracked_arena() }; discard l;
