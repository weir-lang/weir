// corpus.md §5.K.208 R-escape-node-left-in-a-struct-beside-its-arena ❌ R-Escape: a struct literal moves the arena `a` in before it reads `r`, a node of it
// Found by breaking the self-hosted check: with a mutant of `is_taken` (escape.weir) it told otherwise, and no case of a bounded pass showed it.
//~ ERROR R-Escape @7
//~ UNCHECKED outcome
struct P: forget copy { x: Int }
struct WA: forget { r: Ref[home] P, a: Arena }
fn main[al: Alloc]() -> Int { let a = arena[al](); let r = alloc_ref(a, P { x: 2 }); let w = WA { a: a, r: r }; 0}
