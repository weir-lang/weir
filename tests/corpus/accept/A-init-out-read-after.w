// corpus.md §5.K.29 A-init-out-read-after ✅ R-Init: an `&out` referent read and written once every field is set
// `*p` is complete after `p.b = 5`, so `p.a` is an ordinary read and write; `||` for `&&` in uninit_target would read it as unset storage (init.rs:16).
//~ OUTCOME value 14
struct S: forget copy { a: Int, b: Int }
fn init(p: &out S) -> Unit { p.a = 4; p.b = 5; p.a = p.a +% p.b; }
fn main() -> Int {
    let s: S = uninit;
    init(&mut s);
    s.a +% s.b
}
