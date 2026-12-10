// corpus.md §5.O.3 A-leak-ref-box ✅ R-Forget

// `leak_ref(a, new[a.alloc] P { x: 1 })` gives the box up as `forget` does; the interpreter now marks it and what it owns leaked, so releasing `a` does not count it (value 1).
//~ OUTCOME value 1
struct P: forget { x: Int }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let r = with a { leak_ref(a, new[a.alloc] P { x: 1 }) };
    r.x
}
