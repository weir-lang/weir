// corpus.md §5.K.208 R-slice-unsized-argument-beside-an-override ❌ W-Type: no type parameter of a function that another runs for, of a `reflect` bound's or of a `const`'s call is given `Slice u8`, and no variant holds one

// The ways in that R-slice-unsized-type-argument has not: a function with an override takes a type of its own after the trait's, which `g` takes in its turn (R-Override clause 1), a walk of `T`'s fields meets each field's type, and a `const` is evaluated (decision 17705).
// --- shared setup ---
effect Tr<Self_> { tail op go() -> Int row {}; }
handler H for Tr<Int> shared { tail go() { 1 } }
fn Tr__f<Self_, B>[Tr: Tr<Self_> row {diverge}](a: &B) -> Int { 1 }
fn G<B>[Tr: Tr<Int> row {diverge}](a: &B) -> Int { 2 }
canon Tr<Int> = H { Tr__f = G };
fn walks<T: reflect(Tr)>(x: &T) -> Int { 1 }
// --- case ---
//~ ERROR W-Type @16
//~ ERROR W-Type @17
//~ ERROR W-Type @20
//~ ERROR W-Type @21
enum E: forget { V(Slice u8) }
const N: usize = size_of<Slice u8>();
fn main() -> Int {
    let b = b"ab";
    with h = canon Tr<Int> { Tr__f<Int, Slice u8>[h](b) };
    walks<Slice u8>(b)
}
