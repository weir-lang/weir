// corpus.md §5.P.1 R-alloc-outside-activation-dead ❌ R-Owner

// `fn dead() -> Unit { let s = arena(); let b = new[s.alloc] P { x: 1 }; destroy b }` is never called and is still checked: `s.alloc` is available only inside `with s { … }` (§8.14).
//~ ERROR R-Owner @8
struct P: forget { x: Int }
fn dead[al: Alloc]() -> Unit {
    let s = arena[al]();
    let b = new[s.alloc] P { x: 1 };
    destroy b
}
fn main() -> Int { 1 }
