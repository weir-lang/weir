// corpus.md §5.W.1 A-fact-write-other-borrow ✅ R-OverflowFact: an assignment through one borrow forgets only the fields read through borrows that reach what it writes
// `p.i = In { .. }` writes a struct field through `p`; `q` is a distinct parameter (R-Loan *Handing*), so it reaches nothing the write lands in and `q.n < 10` proves `add_proved(q.n, 1u8)` (R-OverflowFact clauses 7 and 9; decision 835: before it, a write wider than an integer field through a borrow forgot every field read through any borrow). 3 + 1.
//~ OUTCOME value 4
struct In: forget copy { x: u8 }
struct S: forget copy { n: u8, i: In }
struct T: forget { n: u8 }
fn f(p: &mut S, q: &T) -> u8 {
    if q.n < 10u8 {
        p.i = In { x: 7u8 };
        add_proved(q.n, 1u8)
    } else { 0u8 }
}
fn main() -> u8 {
    let s = S { n: 0u8, i: In { x: 0u8 } };
    let t = T { n: 3u8 };
    f(&mut s, &t)
}
