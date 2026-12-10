// corpus.md §5.L.11 R-discard-box ❌ R-Forget

// `discard` consumes only linear values: a box would leave its storage without free⟨r⟩ (explicit-drop monitor).
//~ ERROR R-Forget @7
//~ UNCHECKED violation explicit-drop
struct P: forget {x: Int}
fn main[al: Alloc]() -> Int { let a = arena[al](); let b = with a { new[a.alloc] P { x: 1 } }; discard b; 1 }
//| struct P: forget {x: Int}
//| fn main() -> Int { let a = arena(); let b = with a { new[a.alloc] P { x: 1 } }; discard b; 1 }
