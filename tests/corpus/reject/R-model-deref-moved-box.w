// corpus.md §5.K.197 R-model-deref-moved-box ❌ W-Move: `*b` after the box `b` moved to `c`; unchecked, the object-liveness monitor fires at the dereference, in Kernel W (`walk` over an emptied cell) as in the interpreter
//~ ERROR W-Move @8
//~ UNCHECKED violation object-liveness
struct P: forget copy { x: Int }
fn main[al: Alloc, fr: Free]() -> Int {
    let b = new[al] P { x: 1 };
    let c = b;
    let v = *b;
    destroy c;
    v.x
}
