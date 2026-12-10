// corpus.md §5.K.197 R-model-linear-box-scope-exit ❌ R-Linear: a box of a linear struct reaching its scope's end unconsumed; unchecked, the linear monitor fires at the end, in Kernel W (`dropped`'s box arm) as in the interpreter
//~ ERROR R-Linear @6
//~ UNCHECKED violation linear
struct L: linear { n: Int }
fn main[al: Alloc]() -> Int {
    let b = new[al] L { n: 1 };
    1
}
