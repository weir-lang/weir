// corpus.md §5.W.8 R-init-through-uninit-borrow ❌ R-Init: field writes through an uninitialised `&mut S` local
// `s` is a borrow no write has set, so `s.a = 1` writes through a pointer, not into a field of `s` (mutation fuzzer, decision 427). Run unchecked, the write finds no referent.
//~ ERROR R-Init @14
//~ ERROR R-Init @15
//~ ERROR R-Init @16
//~ UNCHECKED ill-formed
struct S: forget copy {
    a: Int,
    b: Int,
}

fn main() -> Int {
    let s: &mut S = uninit;
    s.a = 1;
    s.b = 1;
    s.a
}
