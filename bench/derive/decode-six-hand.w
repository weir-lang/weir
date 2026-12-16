// Hand-written guarded Decode of the six-field struct of decode-six-derived.w.
effect Decode<Self_> { fallible op decode(n: usize) -> Self_ row { Throw }; }
handler DecInt[t: Throw] for Decode<Int> {
    fallible decode(n: usize) { if n == 7 { t.throw("seven") } else { 7 } }
}
canon Decode<Int> = DecInt;
struct Res: destruct { n: Int } drop { }
handler DecRes for Decode<Res> { tail decode(n: usize) { Res { n: 1 } } }
canon Decode<Res> = DecRes;
handler Catch for Throw { raise throw(m: Str) { 0 } }
handler DecSix[t: Throw] for Decode<Six> {
    fallible decode(n: usize) {
        let a = with h = canon Decode<Res>[t] { h.decode(n) };
        let b = with h = canon Decode<Int>[t] { h.decode(n) } on_abort { destroy a; };
        let c = with h = canon Decode<Res>[t] { h.decode(n) } on_abort { destroy a; };
        let d = with h = canon Decode<Int>[t] { h.decode(n) } on_abort { destroy a; destroy c; };
        let e = with h = canon Decode<Res>[t] { h.decode(n) } on_abort { destroy a; destroy c; };
        let g = with h = canon Decode<Int>[t] { h.decode(n) } on_abort { destroy a; destroy c; destroy e; };
        Six { a: a, b: b, c: c, d: d, e: e, g: g }
    }
}
canon Decode<Six> = DecSix;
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
