// corpus.md §5.W.3 R-entry-core-wrapping-paren ❌ R-EntryFact: as R-entry-core-wrapping-arg with the operands parenthesised, `need((p.n) -% (1usize), p.n)`: the message names `sub_proved(p.n, 1usize)`, but no edit is offered, since the operation's text starts inside the left operand's parentheses and replacing it would leave one unmatched
//~ ERROR R-EntryFact @8
struct P: forget { n: usize }

fn need(i: usize, n: usize) -> usize requires i < n { i }

fn f(p: &P) -> usize {
    if 0usize < p.n { need((p.n) -% (1usize), p.n) } else { 0usize }
}

fn main() -> usize {
    let p = P { n: 3usize };
    f(&p)
}
