// corpus.md §5.K.32 A-entry-inert-block-arg ✅ R-EntryFact: a block argument whose tail is transparent is inert
// (kills `src/check/facts.rs:1832:13: delete match arm ExprKind::Block(b) in Checker<'_>::inert`) Evaluating `{ i }` and `{ 3usize }` writes nothing, so the arguments are inert and `i < v.len` tested before the call is `get`'s `i < v.len` (decision 450). Value 5.
//~ OUTCOME value 5
struct V: forget { len: usize }
fn get(v: &V, i: usize, k: usize) -> usize requires i < v.len { i +% k }
fn main() -> usize {
    let v = V { len: 4usize };
    let i = 2usize;
    if i < v.len { get(&v, { i }, { 3usize }) } else { 0usize }
}
