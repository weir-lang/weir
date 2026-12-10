// corpus.md §5.K.29 A-init-whole-assign ✅ R-Init: uninitialised storage set whole by `=` and by `*p =`
// `s = …` on a local and `*p = …` through an `&out` parameter each initialise every field at once (init.rs init_write, whole arms); deleting either arm rejects them as partial field writes.
//~ OUTCOME value 5
struct S: forget copy { a: Int, b: Int }
fn put(p: &out S) -> Unit { *p = S { a: 3, b: 4 }; }
fn main() -> Int {
    let s: S = uninit;
    s = S { a: 1, b: 2 };
    let t: S = uninit;
    put(&mut t);
    s.a +% t.b
}
