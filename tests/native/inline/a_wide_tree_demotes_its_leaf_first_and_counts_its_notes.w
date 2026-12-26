// The review's wide tree (round r14255, `b/gen.py 10 100 5`): a five-line `always` `leaf`, a
// hundred `always` `mid`s each calling it at ten sites, one `root` calling each `mid`.
// Replaces tests/native/inline.rs `a_wide_tree_demotes_its_leaf_first_and_counts_its_notes`.
fn root0(x: u64) -> u64 {
    let a = x;

    a
}
fn main() -> Int {
    let s: u64 = 0u64;
    for i in 0..3 { s = s +% root0(wrap<Int, u64>(i)) };
    wrap<u64, Int>(rem_proved(s, 1000u64))
}

//> outcome: value 3
//> trace:
