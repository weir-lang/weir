// corpus.md §5.K.208 R-escape-an-element-of-a-discarded-array ❌ R-Escape: `t` borrows an element of `a`, which is discarded before `t` is read
// Found by breaking the self-hosted interpreter: with a mutant of `moved` (own.weir) it ended otherwise, and no other case showed it.
//~ ERROR R-Escape @10
//~ UNCHECKED violation object-liveness
struct L: linear { v: Int }
fn main() -> Int {
    let a = [L { v: 2 }];
    let t = array_ref(&a, 0);
    discard a;
    let u = (*t).v;
    u
}
