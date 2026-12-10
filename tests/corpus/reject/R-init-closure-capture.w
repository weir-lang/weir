// corpus.md §5.W.8 R-init-closure-capture ❌ R-Init: a closure reading and writing a captured uninitialised local
// The closure may run before `s` is set, or after; only the enclosing code initialises captured storage (mutation fuzzer, decision 427). Run unchecked, the closure reads the unset value.
//~ ERROR R-Init @13
//~ UNCHECKED ill-formed
struct S: forget copy {
    a: Int,
    b: Int,
}

fn main() -> Int {
    let s: S = uninit;
    let mzf1 = || -> Unit {
        s = s;
    };
    mzf1();
    s.a = 1;
    s.b = 2;
    s.a
}
