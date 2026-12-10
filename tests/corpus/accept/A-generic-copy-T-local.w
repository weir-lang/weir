// corpus.md §5.V A-generic-copy-T-local ✅ W-Move
// A `T: copy` local can be used multiple times without moving, and needs no `destroy` at scope end.
//~ OUTCOME value 14
fn dup_sum<T: copy>(x: T, f: fn(T, T) -> Int) -> Int {
    let a = x;
    let b = x;
    f(a, b)
}
fn main() -> Int {
    dup_sum<Int>(7, |a: Int, b: Int| -> Int { a +% b })
}
