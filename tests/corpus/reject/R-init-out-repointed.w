// corpus.md §5.K.29 R-init-out-repointed ❌ R-Init: `p = q` points `&out` parameter `p` elsewhere before `*p` is set, so `p.a = 1` writes `*q` and the caller reads storage no one set (decision 16731)
// Unchecked, the caller's read finds an uninitialised value.
//~ ERROR R-Init @7
//~ UNCHECKED ill-formed
struct S: forget copy { a: Int }
fn init(p: &out S, q: &mut S) -> Unit {
    p = q;
    p.a = 1;
}
fn main() -> Int {
    let s: S = uninit;
    let o = S { a: 7 };
    init(&mut s, &mut o);
    s.a
}
