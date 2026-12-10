// corpus.md §5.K.197 R-model-arena-inactive-backing ❌ R-Owner: an arena made over `a.alloc` outside `with a`, where that capability is not active; unchecked, the ambient monitor fires at `arena`, in Kernel W (the `arena` step's inactive backing) as in the interpreter
//~ ERROR R-Owner @6
//~ UNCHECKED violation ambient
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let z = arena[a.alloc]();
    destroy z;
    destroy a;
    1
}
