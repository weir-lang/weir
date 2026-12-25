// corpus.md §5.K.77 A-fact-closure-return ✅ R-OverflowFact clause 6: a `return` of a closure called by name brings the code after the call the facts at it, as a `break` does its loop, less those of the locals it ends
// `p.n < 10` holds past `skip(…)`, whichever way its body left (decision 16445).
//~ OUTCOME value 17
struct S: forget { n: usize }
fn g(p: &S, k: usize) -> usize {
    let seen = 0usize;
    let skip = |x: usize| -> Unit { if x == 0usize { return } else { () }; let y = x; if y < 3usize { return } else { () }; seen = x };
    if p.n < 10usize {
        skip(k);
        add_proved(p.n, 1usize) +% seen
    } else { 0usize }
}
fn main() -> usize {
    let s = S { n: 3usize };
    g(&s, 0usize) +% g(&s, 2usize) +% g(&s, 5usize)
}
