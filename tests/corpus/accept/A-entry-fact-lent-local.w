// corpus.md §5.K.32 A-entry-fact-lent-local ✅ R-EntryFact: an `&mut` local handed to a callee lends its pointee, so an empty footprint keeps the fact on its field
// (kills `src/check/facts.rs:2018:9: delete match arm ExprKind::Var(_) in lends_place`) `peek(m)` hands the `&mut` local `m`: the call writes only what `peek`'s footprint covers below `*m`, which is nothing, so `i < m.len` still stands for `get`'s `i < v.len` (decisions 433, 450). Value 6.
//~ OUTCOME value 6
struct V: forget { len: usize }
fn peek(v: &mut V) -> usize { v.len }
fn get(v: &V, i: usize, k: usize) -> usize requires i < v.len { i +% k }
fn main() -> usize {
    let v = V { len: 4usize };
    let m = &mut v;
    let i = 2usize;
    if i < m.len {
        let k = peek(m);
        get(&*m, i, k)
    } else { 0usize }
}
