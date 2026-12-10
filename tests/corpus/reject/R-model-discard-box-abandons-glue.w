// corpus.md §5.K.197 R-model-discard-box-abandons-glue ❌ R-Linear: `discard` of a box whose linear contents hold a field with drop glue would abandon that glue; unchecked, the explicit-drop monitor fires at the `discard`, in Kernel W (`discarded`'s box arm) as in the interpreter
//~ ERROR R-Linear @8
//~ UNCHECKED violation explicit-drop
struct G: destruct {} drop { event("drop:g") }
struct L: linear { g: G }
fn main[al: Alloc]() -> Int {
    let b = new[al] L { g: G {} };
    discard b;
    1
}
