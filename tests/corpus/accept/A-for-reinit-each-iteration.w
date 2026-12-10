// corpus.md §5.K.149 A-for-reinit-each-iteration ✅ W-Move: R-for-reinit-moved-empty-range's neighbour: each iteration moves `s` and assigns it again, so it is owned at the loop's entry, at its back edge and after it
// Value f(0) + f(2) = 1 + 3 = 4.
//~ OUTCOME value 4
struct S: destruct { a: Int }
fn take(s: S) -> Int { s.a }
fn f(n: Int) -> Int {
    let s = S { a: 1 };
    for i in 0..n {
        let v = take(s);
        s = S { a: v +% 1 };
    };
    take(s)
}
fn main() -> Int { f(0) +% f(2) }
