// corpus.md §5.S.2 R-loan-excl-loop-cursor ❌ R-Loan: a loop writes `(*cur).v` while `q` borrows the `v` of `head.next`'s box, which `cur` points at in the second iteration
// The write's place was the first iteration's `v` below `head`, apart from `next.Cons.0.*.v`; now a loan's path covers every pass's, and a write through a borrow holding several loans of its own lies at no known path (decision 1311). Static only: the second iteration's `*q` reads 7 where the freeze promises 2.
//~ ERROR R-Loan @15
enum L: destruct { Cons(Box[heap] Node), Nil }
struct Node: destruct { v: Int, next: L }
fn main[al: Alloc, fr: Free]() -> Int {
    let bx = new[al] Node { v: 2, next: Nil };
    let head = Node { v: 1, next: Cons(bx) };
    let cur = &mut head;
    let acc = 0;
    let i = 0;
    loop {
        if i < 2 {
            match &head.next {
                Cons(b) => { let q = &(**b).v; (*cur).v = 7; acc = acc +% *q; },
                Nil => (),
            };
            match &mut (*cur).next { Cons(b2) => { cur = &mut **b2; }, Nil => () };
            i = add_proved(i, 1);
        } else { break }
    };
    destroy[fr] head;
    acc
}
