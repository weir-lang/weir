// corpus.md §5.W.3 A-ensures-nested-call-requires ✅ R-EntryFact: `need(f(7, w.len), w.len)` judges `need`'s `i < n` where the arguments begin, and arguments that change no term carry there what their evaluation proved of the call's result ghost against any term, `result < w.len` here (decision 9993; the `ensures` hunt's gap g1)
//~ OUTCOME value 7
struct V: forget copy { len: usize, cap: usize }
fn need(i: usize, n: usize) -> usize requires i < n { i }
fn f(x: usize, n: usize) -> usize requires 0 < n ensures result < n { if x < n { x } else { sub_proved(n, 1usize) } }
fn main() -> usize {
    let w = V { len: 8usize, cap: 0usize };
    if 0usize < w.len { need(f(7usize, w.len), w.len) } else { 0usize }
}
