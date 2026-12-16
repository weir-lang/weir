// Hand-written Clone of the enum of clone-enum-derived.w.
effect Clone<Self_> { tail op clone(__self: &Self_) -> Self_; }
handler CloneInt for Clone<Int> { tail clone(__self: &Int) { *__self } }
canon Clone<Int> = CloneInt;
struct Res: destruct { n: Int } drop { }
handler CloneRes for Clone<Res> { tail clone(__self: &Res) { Res { n: __self.n } } }
canon Clone<Res> = CloneRes;
enum Shape: destruct { Dot, Seg(Res, Int) }
handler CloneShape for Clone<Shape> {
    tail clone(__self: &Shape) {
        match &*__self {
            Dot => Dot,
            Seg(r, k) => Seg(with h = canon Clone<Res> { h.clone(r) }, with h = canon Clone<Int> { h.clone(k) }),
        }
    }
}
canon Clone<Shape> = CloneShape;
fn main() -> Int {
    let buf = array_repeat(0u8, 4096);
    let acc = 0;
    for i in 0usize..10000000 {
        let z = match byte_get(array_view(&buf), bit_and(i, 4095)) { Some(x) => from<u8, Int>(x), None => 0 };
        let s = if bit_and(i, 1) == 0 { Dot } else { Seg(Res { n: z }, z +% 3) };
        let c = with h = canon Clone<Shape> { h.clone(&s) };
        let k = match c { Dot => 1, Seg(r, k) => { let n = r.n; destroy r; k +% n } };
        destroy s;
        acc = acc +% k;
    };
    acc
}
