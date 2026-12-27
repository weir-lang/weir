// corpus.md §5.K.29 A-init-out-borrowed-after ✅ value 8: once `*p` is set, `&out` parameter `p` is an `&mut` like any other: borrowed, then pointed elsewhere (decision 16731)
//~ OUTCOME value 8
struct S: forget copy { a: Int }
fn init(p: &out S, q: &mut S) -> Int {
    p.a = 1;
    let z = &mut p;
    let r = (**z).a;
    p = q;
    p.a = 6;
    r
}
fn main() -> Int {
    let s: S = uninit;
    let o = S { a: 0 };
    let r = init(&mut s, &mut o);
    r +% s.a +% o.a
}
