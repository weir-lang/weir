// corpus.md §5.T A-shape-glue-closure-write-after ✅ Drop glue calls a closure writing `self.e` after the payload borrow's last use

// The write retires the payload borrow `p` (decision 278), which is not read again.
//~ OUTCOME value 0
enum Opt: forget copy { Full(Str), Empty }
struct S: destruct { e: Opt } drop {
    match &mut self.e {
        Full(p) => { let f = || -> Unit { self.e = Empty }; event(*p); f() },
        Empty => (),
    }
}
fn main() -> Int {
    let s = S { e: Full("x") };
    destroy s;
    0
}
