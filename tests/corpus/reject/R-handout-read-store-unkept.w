// corpus.md §5.W.17 R-handout-read-store-unkept ❌ R-HandOut clause 4: a clause stores, through `out`, a borrow of what `*h` holds read out of `*h`, though `put` does not declare `h` `keep` (decision 6930)
// A value read through `h`'s referent holds that referent (R-HandOut clause 7 reads contents only for an unlent clause's one borrow-carrying parameter), so the store is of `h` and needs `keep`. Accepted, the perform would cross no argument and `s.r` would outlive the write to `p`. Unchecked, `(*s.r).a` reads `p` after the write (frozen-referent). With `keep` it checks: A-handout-read-store-kept.
//~ ERROR R-HandOut @10
//~ UNCHECKED violation frozen-referent
struct Two: forget { a: Int, b: Int }
struct Holder: forget { t: &Two }
struct Slot: forget { r: &Two }
effect Put { tail op put(h: &Holder, out: &mut Slot) -> Unit; }
handler P for Put {
    tail put(h: &Holder, out: &mut Slot) { let t = (*h).t; (*out).r = t; }
}
fn main() -> Int {
    let p = Two { a: 3, b: 4 };
    let q = Two { a: 5, b: 6 };
    let s = Slot { r: &q };
    with g = P {
        let h = Holder { t: &p };
        g.put(&h, &mut s)
    };
    p.a = 9;
    (*s.r).a
}
