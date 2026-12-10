// corpus.md §5.W.17 A-variant-lit-fieldless ✅ W-FieldLoop: `[v] {}` builds the variant a binder is on, of a type no variant of which has a payload field

// `[v] {}` is variant `v`, evaluating nothing (W-FieldLoop clause 5): `by_index` returns it from the iteration whose index is asked for, in a plain function and a `const`; `mark` builds it at `Mark<T>` for any `T`, whose declaration gives no variant a field; `same` rebuilds the variant `comptime match` binds; `blank` builds the one variant of a struct with no field. Value: G (3) + B (4) × 10 + the const's V (5) × 100 + `On` (1) × 1000 + O (1) × 10000 = 11543.
// --- shared setup ---
enum Colour: forget copy { R, O, Y, G, B, V }
enum Mark<T>: forget copy { Off, On }
struct Blank: forget copy {}
fn by_index(n: usize) -> Colour {
    comptime for v in variants<Colour>() {
        if v.index == n { return [v] {} } else { () }
    };
    R()
}
fn mark<T>(n: usize) -> Mark<T> {
    comptime for v in variants<Mark<T>>() {
        if v.index == n { return [v] {} } else { () }
    };
    Off<T>()
}
fn same(x: &Colour) -> Colour { comptime match &*x { [v] => [v] {} } }
fn blank() -> Blank { let b = Blank {}; comptime for v in variants<Blank>() { b = [v] {} }; b }
const FIFTH: Colour = by_index(5usize);
fn code(c: Colour) -> Int { match c { R => 0, O => 1, Y => 2, G => 3, B => 4, V => 5 } }
// --- case ---
//~ OUTCOME value 11543
//~ TRACE
fn main() -> Int {
    let m = match mark<Int>(1usize) { Off => 0, On => 1 };
    let b = blank();
    let o = O();
    code(by_index(3usize)) +% code(by_index(4usize)) *% 10 +% code(FIFTH) *% 100 +% m *% 1000 +% code(same(&o)) *% 10000
}
