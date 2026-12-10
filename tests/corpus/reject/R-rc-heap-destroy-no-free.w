// corpus.md §5.K.14 R-rc-heap-destroy-no-free ❌ R-DropRow: destroying a heap `Rc` frees its cell through `free⟨heap⟩`, which is not in Δ when no `Free[heap]` is in scope (as for a box); `g` has no `Alloc[heap]`, which would supply it (decision 637)
//~ ERROR R-DropRow @8
struct P: forget { x: Int }
fn f[al: Alloc[heap]]() -> Int {
    g(rc[al](P { x: 1 }))
}
fn g(c: Rc[heap] P) -> Int {
    destroy[] c;
    1
}
fn main[al: Alloc[heap]]() -> Int { f[al]() }
