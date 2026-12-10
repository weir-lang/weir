// corpus.md §5.W.17 R-handout-read-declared-self ❌ R-HandOut clause 6: R-handout-read-declared-origins with `-> &{self} Int`: a clause hands out a borrow of what `*h` holds, read out of `*h`, under a declaration naming only the state (decision 6930)
// The perform site takes `r` to borrow `g`'s state only, so the write to `p` while `r` is live passes there. Unchecked, `*r` reads `p` after the write (frozen-referent).
//~ ERROR R-HandOut @9
//~ UNCHECKED violation frozen-referent
struct Two: forget { a: Int, b: Int }
struct Holder: forget { t: &Two }
effect Get { tail op get(h: &Holder) -> &{self} Int; }
handler G(n: Int) for Get {
    tail get(h: &Holder) { let t = (*h).t; &(*t).a }
}
fn main() -> Int {
    let p = Two { a: 3, b: 4 };
    let h = Holder { t: &p };
    with g = G(1) {
        let r = g.get(&h);
        p.a = 9;
        *r
    }
}
