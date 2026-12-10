// corpus.md §5.W.8 R-init-through-uninit-rc ❌ R-Init: a field write through an uninitialised `Rc` local
// Only a struct held in the local itself is initialised field by field; `s.a` on an `Rc[_] S` writes through a handle no write has set (mutation fuzzer, decision 427). Run unchecked, the write finds no cell.
//~ ERROR R-Init @13
//~ UNCHECKED ill-formed
struct S: forget copy {
    a: Int,
    b: Int,
}

fn main() -> Int {
    let s: Rc[_] S = uninit;
    {
        s.a = 1;
    };
    0
}
