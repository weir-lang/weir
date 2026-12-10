// corpus.md §5.W.17 A-handout-read-store-kept ✅ R-HandOut clause 4: R-handout-read-store-unkept's neighbour: `put` declares `h: keep &Holder`, so a clause may store through `out` a borrow of what `*h` holds, read out of `*h`, and the perform crosses `h` into `s` (decision 6930)
// Nothing writes `p` while `s.r` lives; value 3.
//~ OUTCOME value 3
struct Two: forget { a: Int, b: Int }
struct Holder: forget { t: &Two, o: Option<&Two> }
struct Holder2: forget { w: &Holder }
struct Slot: forget { r: &Two }
effect Put { tail op put(h: keep &Holder, out: &mut Slot) -> Unit; }
handler P for Put {
    tail put(h: &Holder, out: &mut Slot) { let t = (*h).t; (*out).r = t; }
}
fn main() -> Int {
    let p = Two { a: 3, b: 4 };
    let q = Two { a: 5, b: 6 };
    let z = Two { a: 7, b: 8 };
    let s = Slot { r: &z };
    with g = P {
        let h = Holder { t: &p, o: None<&Two> };
        g.put(&h, &mut s)
    };
    (*s.r).a
}
