// corpus.md §5.W.17 R-handout-read-declared-origins ❌ R-HandOut clause 6: a clause whose op declares its result's origins `-> &{d} Int` hands out a borrow of what `*h` holds, read out of `*h`; the declaration does not name `h` (decision 6930)
// Only an unlent clause's one borrow-carrying parameter's referent is read for its contents (R-HandOut clause 7); here `let t = (*h).t` holds the referent `*h` and the result may borrow it, so the declared `{d}` is short. Accepted, the caller would take `r` to borrow `q` only and write `p` under it. Unchecked, `*r` reads `p` after the write (frozen-referent). A hunt row of decision 6930's first version, which read every clause parameter's referent for its contents.
//~ ERROR R-HandOut @9
//~ UNCHECKED violation frozen-referent
struct Two: forget { a: Int, b: Int }
struct Holder: forget { t: &Two }
effect Get { tail op get(h: &Holder, d: &Two) -> &{d} Int; }
handler G for Get {
    tail get(h: &Holder, d: &Two) { let t = (*h).t; &(*t).a }
}
fn main() -> Int {
    let p = Two { a: 3, b: 4 };
    let q = Two { a: 5, b: 6 };
    let r = with g = G {
        let h = Holder { t: &p };
        g.get(&h, &q)
    };
    p.a = 9;
    *r
}
