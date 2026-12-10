// corpus.md §5.K.197 R-model-project-linear-box-temp ❌ R-Linear: a field projected out of a boxed linear temporary consumes it only in part; unchecked, the linear monitor fires at the projection, in Kernel W (`projectV` of a box) as in the interpreter
//~ ERROR R-Linear @6
//~ UNCHECKED violation linear
struct L: linear { n: Int, m: Int }
fn main[al: Alloc]() -> Int {
    (new[al] L { n: 1, m: 2 }).n
}
