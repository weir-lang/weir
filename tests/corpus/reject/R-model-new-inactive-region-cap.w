// corpus.md §5.K.197 R-model-new-inactive-region-cap ❌ R-Owner: `new[a.alloc]` outside `with a`, where that capability is not active; unchecked, the ambient monitor fires at the allocation, in Kernel W (`allocBox` through an inactive root instance) as in the interpreter
//~ ERROR R-Owner @7
//~ UNCHECKED violation ambient
struct P: forget { x: Int }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let b = new[a.alloc] P { x: 1 };
    let v = b.x;
    destroy a;
    v
}
