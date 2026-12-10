// corpus.md §5.K.33 A-entry-fact-forwarded-mut ✅ R-EntryFact: an `&mut` parameter passed on as a call argument has the callee's footprint
// (kills `src/check/expr.rs:277:71: replace && with || in Checker<'p>::check_expr_kind`, `src/check/expr.rs:277:74: delete ! in Checker<'p>::check_expr_kind`) `fwd` hands `v` to `setk`, which writes only `k`, so `i < v.len` survives `fwd(&mut v)`. Value 3.
//~ OUTCOME value 3
struct V: forget { len: usize, k: usize }
fn setk(v: &mut V) -> Unit { v.k = 1usize }
fn fwd(v: &mut V) -> Unit { setk(v) }
fn get(v: &V, i: usize) -> usize requires i < v.len { i }
fn main() -> usize {
    let v = V { len: 4usize, k: 0usize };
    let i = 2usize;
    if i < v.len { fwd(&mut v); get(&v, i) +% v.k } else { 0usize }
}
