// corpus.md §5.S.3 R-loan-hand-loop-cursor ❌ R-Loan: a loop hands `&mut (*cur).o` beside a payload of `head.next`'s box, where `cur` points at `head` in the first iteration and at that box's contents in the second
// A loan taken in a loop is one node for every iteration, so its place covers the path each pass reaches it by: `(*cur).o` is `o` in the first pass and `next.Cons.0.*.o` in the second, joined to a path known only up to `cur`'s storage (decision 1311). Had it kept the first pass's `o`, the two places would be apart. Unchecked, the second iteration's `clear` reads `*q` after `N` is stored over its payload.
//~ ERROR R-Loan @18
//~ UNCHECKED violation shape
enum E: destruct { V(Int), N }
enum L: destruct { Cons(Box[heap] Node), Nil }
struct Node: destruct { o: E, next: L }
fn clear(o: &mut E, q: &Int) -> Int { *o = N; *q }
fn main[al: Alloc, fr: Free]() -> Int {
    let bx = new[al] Node { o: V(2), next: Nil };
    let head = Node { o: V(1), next: Cons(bx) };
    let cur = &mut head;
    let acc = 0;
    let i = 0;
    loop {
        if i < 2 {
            match &head.next {
                Cons(b) => match &(**b).o { V(q) => { acc = acc +% clear(&mut (*cur).o, q); }, N => () },
                Nil => (),
            };
            match &mut (*cur).next { Cons(b2) => { cur = &mut **b2; }, Nil => () };
            i = add_proved(i, 1);
        } else { break }
    };
    destroy[fr] head;
    acc
}
