// corpus.md §5.K.207 R-residual-limit-destroy-by-alloc ❌ R-Residual: a `within` block that excludes `Free` gives a box back by its `Alloc`
// `destroy[al] b` frees by `al`, which the block is charged for as for a perform. (decision 16718).
//~ ERROR R-Residual @6
//~ UNCHECKED violation effect-row
limit nf = names except { Free };
fn f[al: Alloc]() -> Unit { let b = new[al](5); within nf { destroy[al] b } }
fn main[al: Alloc]() -> Unit { f[al]() }
