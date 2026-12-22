// corpus.md §5.K.68 A-dead-cond-branch-capability ✅ R-Escape: a branch whose condition is `true` or `false` on every path performs on a capability, reads a local, and holds a loop
// `v || true` and `v && false` as the surface writes them, `if`s of `Bool` literals: one of the two paths they leave on is dead (decision 730), and code on it is checked in the state that path ended in, as code after a `return` is. Started from an empty state, every capability read as one whose `with` had ended (R-Escape) (decision 15975).
//~ OUTCOME value 7
//~ TRACE one, one
effect Log { tail op log(n: Str) -> Unit; }
handler Tr for Log { tail log(n: Str) { event(n) } }
struct L: destruct { n: Int }
fn either[l: Log](v: Bool) -> Int {
    let x = L { n: 7 };
    if (if v { true } else { true }) { l.log("one") } else { l.log("two") };
    if (if v { false } else { false }) {
        l.log("three");
        for i in 0..x.n { loop { if i == 2 { break } else { l.log("four"); return i } } }
    } else {
        ()
    };
    let n = x.n;
    destroy x;
    n
}
fn main() -> Int {
    with l = Tr {
        let a = either[l](true);
        let b = either[l](false);
        a
    }
}
