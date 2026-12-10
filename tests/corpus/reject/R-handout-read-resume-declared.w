// corpus.md §5.W.17 R-handout-read-resume-declared ❌ R-HandOut clause 6: a `once` clause resumes with a borrow of what `*h` holds, read out of `*h`, though the op declares its result `-> &{d} Int` (decision 6930)
// The `resume` value is the op result and is judged by the declaration as the clause's value is. Unchecked, `*r` reads `p` after the write (frozen-referent).
//~ ERROR R-HandOut @11
//~ UNCHECKED violation frozen-referent
struct Two: forget { a: Int, b: Int }
struct Holder: forget { t: &Two, o: Option<&Two> }
struct Holder2: forget { w: &Holder }
struct Slot: forget { r: &Two }
effect Get { once op get(h: &Holder, d: &Two) -> &{d} Int; }
handler G for Get {
    once get(h: &Holder, d: &Two) cont k { let t = (*h).t; resume k(&(*t).a) }
}
fn main() -> Int {
    let p = Two { a: 3, b: 4 };
    let q = Two { a: 5, b: 6 };
    let z = Two { a: 7, b: 8 };
    let r = with g = G {
        let h = Holder { t: &p, o: None<&Two> };
        g.get(&h, &z)
    };
    p.a = 9;
    *r
}
