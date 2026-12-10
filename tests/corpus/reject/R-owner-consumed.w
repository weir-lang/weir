// corpus.md §5.K.5 R-owner-consumed ❌ R-Escape

// Passing `a` by value ends its ownership. `eat(a)` consumes the owner; `l` refers into the released region.
//~ ERROR R-Escape @12
//~ UNCHECKED violation region-liveness
struct P: forget { x: Int }
fn eat(a: Arena) -> Unit { () }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let l = alloc_ref(a, P { x: 1 });
    eat(a);
    l.x
}
//| let l = alloc_ref(a, P { x: 1 }); eat(a); l.x
