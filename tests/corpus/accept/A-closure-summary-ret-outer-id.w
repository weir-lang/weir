// corpus.md §5.K.30 A-closure-summary-ret-outer-id ✅ R-Escape: a closure returning a summarised closure's result keeps the borrow when the outer ids of its captures differ
// `get`'s result names the outer `x`, which `twice` must rename to its own copy: kills src/check/eff.rs:1876 delete `ret_from`.
//~ OUTCOME value 3
fn main() -> Int {
    { let t1 = 1; let t2 = 2; let t3 = 3; () };
    let x = 3;
    let r = &x;
    let get = || -> &Int { r };
    let twice = || -> &Int { let z = 9; get() };
    let p = twice();
    *p
}
