// corpus.md §5.K.208 R-slice-unsized-type-argument ❌ W-Type: no type parameter is given `Slice u8`: a struct's, an enum's, a function's, a handler's, an effect's, a `canon`'s or a built-in's

// Every argument code writes for a type parameter is a type that code writes, which W-Type refuses unsized wherever it stands. R-Canon clause 1 rests on it: `&T` is no `&Slice u8` (decision 17705).
// --- shared setup ---
struct W<T>: forget copy { x: Int }
effect Tr<Self_> { tail op go(__self: &Self_) -> Int; }
effect Of<Self_, A> { tail op of(__self: &Self_) -> Int; }
handler H<T> for Tr<T> { tail go(__self: &T) { 1 } }
handler Hr<T> for Tr<&T> { tail go(__self: &&T) { 1 } }
handler HOf<A> for Of<Int, A> { tail of(__self: &Int) { 1 } }
canon<T> Tr<T> = H<T>;
fn f<T>(x: &T) -> Int { 1 }
// --- case ---
//~ ERROR W-Type @27
//~ ERROR W-Type @28
//~ ERROR W-Type @29
//~ ERROR W-Type @30
//~ ERROR W-Type @31
//~ ERROR W-Type @32
//~ ERROR W-Type @33
//~ ERROR W-Type @36
//~ ERROR W-Type @37
//~ ERROR W-Type @38
//~ ERROR W-Type @39
//~ ERROR W-Type @40
//~ ERROR W-Type @41
fn a_struct(w: &W<Slice u8>) -> Int { 1 }
fn an_enum(w: &Option<Slice u8>) -> Int { 1 }
fn a_capability[h: Tr<Slice u8>](x: &Slice u8) -> Int { h.go(x) }
fn a_bound<T: canon(Of<Slice u8>)>(x: &T) -> Int { 1 }
effect By<A = Slice u8> { tail op by(x: &A) -> Int; }
handler Hb for Tr<Slice u8> { tail go(__self: &Slice u8) { 1 } }
canon Of<Int, Slice u8> = HOf<Slice u8>;
fn main() -> Int {
    let b = b"ab";
    let w = W<Slice u8> { x: 1 };
    let n = None<Slice u8>;
    f<Slice u8>(b);
    size_of<Slice u8>();
    with h = Hr<Slice u8> { h.go(&b) };
    with h = canon Tr<Slice u8> { h.go(b) }
}
