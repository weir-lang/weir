// corpus.md §5.W.3 R-entry-core-wrapping-arg ❌ R-EntryFact: `need(k -% 1usize, k)` under `0usize < k` passes a wrapping difference, which no fact follows, though the facts keep `sub_proved(k, 1usize)` in range; Core W has no `-`, so the machine-applicable fix writes that call, which computes the same and checks
//~ ERROR R-EntryFact @6
fn need(i: usize, n: usize) -> usize requires i < n { i }

fn f(k: usize) -> usize {
    if 0usize < k { need(k -% 1usize, k) } else { 0usize }
}

fn main() -> usize {
    f(3usize)
}
