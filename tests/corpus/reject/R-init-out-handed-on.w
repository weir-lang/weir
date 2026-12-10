// corpus.md §5.W.8 R-init-out-handed-on ❌ R-Init: an `&out` borrow handed to a reader before `*p` is initialised
// `peek` takes `&mut S` and reads `p.a`; handing it `p` while `*p` is unset would read uninitialised storage, so using `p` as a value is a read of `*p`.
//~ ERROR R-Init @7
struct S: forget copy { a: Int, b: Int }
fn peek(p: &mut S) -> Int { p.a }
fn init(p: &out S) -> Int {
    let r = peek(p);
    p.a = 1;
    p.b = 2;
    r
}
fn main() -> Int {
    let s: S = uninit;
    init(&mut s)
}
