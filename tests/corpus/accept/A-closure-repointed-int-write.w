// corpus.md §5.S.1 A-closure-repointed-int-write ✅ a closure's write through a re-pointable reference, its body reading an owned `Int` capture

// `r` may point at `x` (an `Int` capture) when the closure runs, but the body reads `x` and writes `c` and no child is pending, so nothing races. Value 2.
//~ OUTCOME value 2
fn main() -> Int {
    let x = 1;
    let c = 0;
    let r = &mut c;
    let f = || -> Unit { *r = x +% 1; };
    f();
    c
}
