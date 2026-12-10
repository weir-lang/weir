// corpus.md §5.K.29 A-init-out-plain-overwrite ✅ R-Init: an `&out` argument overwrites an initialised local that needs no destruction
// Nothing needing destruction is overwritten, so no W-ExplicitDrop; the call sets `s` whole (init.rs init_by_call, `!was_uninit`).
//~ OUTCOME value 5
struct S: forget copy { a: Int, b: Int }
fn put(p: &out S) -> Unit { p.a = 4; p.b = 1; }
fn main() -> Int {
    let s = S { a: 0, b: 0 };
    put(&mut s);
    s.a +% s.b
}
