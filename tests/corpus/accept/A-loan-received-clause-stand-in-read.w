// corpus.md §5.S.2 A-loan-received-clause-stand-in-read ✅ value 5: R-loan-received-clause-stand-in-stored's neighbour, the borrow of what `(*x).a` points to held in a clause local and stored nowhere (decision 7148)
// The clause leaves `*x` as it found it, so the perform site's write through `s.a` ends nothing `s.b` holds. Value 5.
//~ OUTCOME value 5
struct S3: forget { a: &mut Int, b: &Int }
effect Poke { tail op poke(x: &mut S3) -> Int; }
handler HP for Poke {
    tail poke(x: &mut S3) {
        let k = &*(*x).a;
        *k +% *(*x).b
    }
}
fn main() -> Int {
    let n = 1;
    let m = 2;
    let s = S3 { a: &mut n, b: &m };
    let v = with c = HP { c.poke(&mut s) };
    *s.a = 7;
    let w = *s.b;
    v +% w
}
