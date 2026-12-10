// corpus.md §5.W.17 A-handout-read-lent-undeclared ✅ R-HandOut clause 5: an op whose result `-> &Int` declares no origins lends from every borrow parameter, so a clause may hand out a borrow of what `*h` holds, read out of `*h` through a match join of its fields (decision 6930)
// The caller takes `r` to borrow `h`'s referent and what it reaches, `p` among them, so a write to `p` while `r` lives would be R-Loan there; none comes. Value 3.
//~ OUTCOME value 3
struct Two: forget { a: Int, b: Int }
struct Holder: forget { t: &Two, o: Option<&Two> }
struct Holder2: forget { w: &Holder }
struct Slot: forget { r: &Two }
effect Get { tail op get(h: &Holder) -> &Int; }
handler G for Get {
    tail get(h: &Holder) { let t = match (*h).o { Some(x) => x, None => (*h).t }; &(*t).a }
}
fn main() -> Int {
    let p = Two { a: 3, b: 4 };
    let q = Two { a: 5, b: 6 };
    let h = Holder { t: &q, o: Some<&Two>(&p) };
    let r = with g = G { g.get(&h) };
    *r
}
