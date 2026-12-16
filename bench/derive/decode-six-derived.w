// Derived Decode of a six-field struct as a reflected literal (decision 823).
effect Decode<Self_> { fallible op decode(n: usize) -> Self_ row { Throw }; }
handler DecInt[t: Throw] for Decode<Int> {
    fallible decode(n: usize) { if n == 7 { t.throw("seven") } else { 7 } }
}
canon Decode<Int> = DecInt;
struct Res: destruct { n: Int } drop { }
handler DecRes for Decode<Res> { tail decode(n: usize) { Res { n: 1 } } }
canon Decode<Res> = DecRes;
handler Catch for Throw { raise throw(m: Str) { 0 } }
handler DeriveDecode<T: reflect struct(Decode)>[t: Throw] for Decode<T> {
    fallible decode(n: usize) { T { [f]: with h = canon Decode<f>[t] { h.decode(n) } } }
}
canon Decode<Six> = DeriveDecode<Six>;
struct Six: destruct { a: Res, b: Int, c: Res, d: Int, e: Res, g: Int }
fn main() -> Int {
    let buf = array_repeat(0u8, 4096);
    with t = Catch {
        let acc = 0;
        for i in 0usize..10000000 {
            let z = match byte_get(array_view(&buf), bit_and(i, 4095)) { Some(x) => from<u8, usize>(x), None => 0usize };
            let s = with h = canon Decode<Six>[t] { h.decode(bit_and(i, 3) +% z) };
            acc = acc +% s.b +% s.g;
            destroy s;
        };
        acc
    }
}
