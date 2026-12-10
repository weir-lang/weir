// corpus.md §5.W.3 R-entry-core-wrapping-paren-rhs ❌ R-EntryFact: as R-entry-core-wrapping-paren with only the right operand parenthesised, `need(p.n -% (1usize), p.n)`: the operation's text holds its parentheses whole, so the machine-applicable edit writes `sub_proved(p.n, 1usize)` over it
//~ ERROR R-EntryFact @8
struct P: forget { n: usize }

fn need(i: usize, n: usize) -> usize requires i < n { i }

fn f(p: &P) -> usize {
    if 0usize < p.n { need(p.n -% (1usize), p.n) } else { 0usize }
}

fn main() -> usize {
    let p = P { n: 3usize };
    f(&p)
}
