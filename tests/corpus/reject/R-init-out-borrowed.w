// corpus.md §5.K.29 R-init-out-borrowed ❌ R-Init: `z = &mut p` borrows `&out` parameter `p` before `*p` is set, and `peek(*z)` reads the storage through it (decision 16731)
// A borrow of `p` reaches `*p` as a value of it does. Only the value was refused. Unchecked, the read finds an uninitialised value.
//~ ERROR R-Init @8
//~ UNCHECKED ill-formed
struct S: forget copy { a: Int }
fn peek(p: &mut S) -> Int { p.a }
fn init(p: &out S) -> Int {
    let z = &mut p;
    let r = peek(*z);
    p.a = 1;
    r
}
fn main() -> Int {
    let s: S = uninit;
    init(&mut s)
}
