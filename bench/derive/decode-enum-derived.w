// Derived Decode of an enum: a variant literal per tag (decision 823, systems.md §12.13.2).
effect Decode<Self_> { fallible op decode(n: usize) -> Self_ row { Throw }; }
handler DecInt[t: Throw] for Decode<Int> {
    fallible decode(n: usize) { if n == 7 { t.throw("seven") } else { 7 } }
}
canon Decode<Int> = DecInt;
struct Res: destruct { n: Int } drop { }
handler DecRes for Decode<Res> { tail decode(n: usize) { Res { n: 1 } } }
canon Decode<Res> = DecRes;
handler Catch for Throw { raise throw(m: Str) { 0 } }
handler DeriveDecode<T: reflect(Decode)>[t: Throw] for Decode<T> {
    fallible decode(n: usize) {
        comptime for v in variants<T>() {
            if v.index == n {
                return [v] { [f]: with h = canon Decode<f>[t] { h.decode(n) } }
            } else { () }
        };
        t.throw("tag")
    }
}
canon Decode<Shape> = DeriveDecode<Shape>;
enum Shape: destruct { Dot, Seg(Res, Int) }
fn main() -> Int {
    let buf = array_repeat(0u8, 4096);
    with t = Catch {
        let acc = 0;
        for i in 0usize..10000000 {
            let z = match byte_get(array_view(&buf), bit_and(i, 4095)) { Some(x) => from<u8, usize>(x), None => 0usize };
            let s = with h = canon Decode<Shape>[t] { h.decode(bit_and(i, 1) +% z) };
            let k = match s { Dot => 1, Seg(r, k) => { destroy r; k } };
            acc = acc +% k;
        };
        acc
    }
}
