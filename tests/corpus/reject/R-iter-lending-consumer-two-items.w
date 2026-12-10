// corpus.md §5.W.17 R-iter-lending-consumer-two-items ❌ R-Loan: a trait whose `next` writes a borrow of its receiver in its result (`Option<&{__self} T>`) lends, so a generic consumer holding one item across a second pull ends that item's loan (decision 4094)
// The lending form needs no second trait family: the declared origin `{__self}` makes each item hold the `&mut j` loan (R-HandOut clauses 6, 7), and the second `it.next(&mut j)` ends it (R-Loan clause 15), so reading `a` after it is R-Loan. Static only: the second pull overwrites what `a` reads, which no monitor forbids.
//~ ERROR R-Loan @15
effect Lend<Self_, T> { tail op next(__self: &mut Self_) -> Option<&{__self} T>; }
struct Buf2: destruct { a: Int, n: Int } drop { event("drop") }
handler Lend__Buf2 for Lend<Buf2, Int> {
    tail next(__self: &mut Buf2) { __self.n = __self.n +% 1; __self.a = __self.n; Some<&Int>(&__self.a) }
}
canon Lend<Buf2, Int> = Lend__Buf2;
fn two<I>[it: Lend<I, Int> row {diverge}](i: I) -> Int {
    let j = i;
    let a = it.next(&mut j);
    let b = it.next(&mut j);
    destroy b;
    let v = match a { Some(p) => *p, None => 0 };
    destroy j;
    v
}
fn main() -> Int { with it = canon Lend<Buf2, Int> { two<Buf2>[it](Buf2 { a: 0, n: 0 }) } }
