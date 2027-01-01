// corpus.md §5.W.17 A-override-runs-everywhere ✅ R-Override: what a `canon` declaration's braces name runs in a direct call, through a generic caller, from another function of the trait's and at a nested type; a type with none runs the trait's

// `Same__twice` is generic in the trait's argument, as a provided method lowers to. `u8` has a function of its own for it and `Bool` none. `wide` calls it at its parameter, as a generic caller does, and `Same__both` as another provided method does. A handler installed by name serves the call in place of the canonical one, so the trait's body runs over it. The last is false: value 3.
// --- shared setup ---
effect Same<Self_> { tail op same(__self: &Self_, o: &Self_) -> Bool row {}; }
fn Same__twice<Self_>[Same: Same<Self_> row {diverge}](a: &Self_, b: &Self_) -> Bool { event("trait"); if Same.same(a, b) { Same.same(b, a) } else { false } }
fn Same__both<Self_>[Same: Same<Self_> row {diverge}](a: &Self_) -> Bool { Same__twice<Self_>[Same](a, a) }
handler Same__u8 for Same<u8> shared { tail same(__self: &u8, o: &u8) { *__self == *o } }
fn Same__u8__twice[Same: Same<u8> row {diverge}](a: &u8, b: &u8) -> Bool { event("u8"); *a == *b }
canon Same<u8> = Same__u8 { Same__twice = Same__u8__twice };
handler Same__Bool for Same<Bool> shared { tail same(__self: &Bool, o: &Bool) { if *__self { *o } else { if *o { false } else { true } } } }
canon Same<Bool> = Same__Bool;
handler Never for Same<u8> shared { tail same(__self: &u8, o: &u8) { false } }
// --- case ---
//~ OUTCOME value 3
//~ TRACE u8, u8, u8, trait, trait
fn wide<T>[Same: Same<T> row {diverge}](a: &T) -> Int { if Same__twice<T>[Same](a, a) { 1 } else { 0 } }
fn both<T>[Same: Same<T> row {diverge}](a: &T) -> Int { if Same__both<T>[Same](a) { 1 } else { 0 } }
fn main() -> Int {
    let n = 1u8;
    let t = true;
    let direct = with h = canon Same<u8> { if Same__twice<u8>[h](&n, &n) { 0 } else { 100 } };
    let a = with h = canon Same<u8> { wide<u8>[h](&n) +% both<u8>[h](&n) };
    let b = with h = canon Same<Bool> { wide<Bool>[h](&t) };
    let c = with h = Never() { wide<u8>[h](&n) };
    direct +% a +% b +% c
}
