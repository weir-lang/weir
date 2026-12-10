// corpus.md §5.W.17 A-reflect-literal-field-exits ✅ W-FieldLoop clause 5: a reflected literal's field copy holding a loop it breaks out of, and one whose copy continues the loop around the literal
// `In` breaks a loop inside each field's copy: the exit stays inside the literal, which destroys none of the fields it has evaluated. `Out` continues the loop around the literal from field `b`'s copy on the first pass: the exit leaves the literal, which destroys `a`, then the second pass builds both. Each `drop` is one `D` destroyed: two before `in`, for `In`'s value, and three before `out`, for `Out`'s. Value 0.
//~ OUTCOME value 0
//~ TRACE drop, drop, in, drop, drop, drop, out
effect Default<Self_> { tail op default() -> Self_; }
struct D: destruct { n: Int } drop { event("drop") }
handler DefD for Default<D> { tail default() { D { n: 1 } } }
canon Default<D> = DefD;
handler LoopIn<T: reflect struct(Default)> for Default<T> {
    tail default() {
        T { [f]: {
            let i = 0;
            loop { if i == 1 { break } else { i = i +% 1 } };
            with h = canon Default<f> { h.default() }
        } }
    }
}
handler LoopOut<T: reflect struct(Default)> for Default<T> {
    tail default() {
        let n = 0;
        loop {
            n = n +% 1;
            let m = 0;
            let t = T { [f]: {
                m = m +% 1;
                if n == 1 { if m == 2 { continue } else { () } } else { () };
                with h = canon Default<f> { h.default() }
            } };
            break t
        }
    }
}
struct In: destruct { a: D, b: D }
canon Default<In> = LoopIn<In>;
struct Out: destruct { a: D, b: D }
canon Default<Out> = LoopOut<Out>;
fn main() -> Int {
    let s = with h = canon Default<In> { h.default() };
    destroy s;
    event("in");
    let t = with h = canon Default<Out> { h.default() };
    destroy t;
    event("out");
    0
}
