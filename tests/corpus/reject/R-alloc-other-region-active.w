// corpus.md §5.K.14 R-alloc-other-region-active ❌ R-Owner

// `s.alloc` taken inside `with t { … }` for a different region `t`: activation is per region, so the first `alloc` still fires ambient (ambient monitor). (kills `src/interp.rs:584: replace && with || in activated`)
//~ ERROR R-Owner @7
//~ UNCHECKED violation ambient
struct P: forget { x: Int }
fn main[al: Alloc]() -> Unit { let s = arena[al](); let t = arena[al](); let b = with t { new[s.alloc] P { x: 1 } }; destroy b }
//| let s = arena(); let t = arena(); let b = with t { new[s.alloc] P { x: 1 } }; destroy b
