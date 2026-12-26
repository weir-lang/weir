// corpus.md §5.K.208 R-escape-a-struct-that-borrows-itself-stored-twice ❌ R-Escape: `s.b` borrows `s.a`, stored there twice over, and `let t = s` moves `s` out from under it
// Found by breaking the self-hosted check: with a mutant of `Nodes::stales` (nodes.weir) it told otherwise, and no other case showed it.
//~ ERROR R-Escape @13
//~ UNCHECKED violation object-liveness
struct S: forget { a: Int, b: &Int }
fn main() -> Int {
    let x = 0;
    let s = S { a: 41, b: &x };
    let r = &s.a;
    s.b = r;
    s.b = r;
    let t = s;
    *t.b
}
