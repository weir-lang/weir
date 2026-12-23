// corpus.md §5.W.16 R-const-borrow-mut ❌ W-Type: a static is never written: no `&mut` of a constant, and no write through its `&` (W-Const clause 7, decision 16000)
// The `&mut` of a `const`, of an array literal and of an empty array, then an assignment, a `replace` and an element store through a `&` of `ONE`: each would change what every other use reads.
//~ UNCHECKED violation frozen-referent
//~ ERROR W-Type @14
//~ ERROR W-Type @15
//~ ERROR W-Type @16
//~ ERROR W-Type @19
//~ ERROR W-Type @20
//~ ERROR W-Type @21
// --- shared setup ---
struct One: forget copy { n: Int, xs: Array[2] Int }
const ONE: One = One { n: 7, xs: [1, 2] };
// --- case ---
fn whole() -> &mut One { &mut ONE }
fn lit() -> &mut Array[2] Int { &mut [1, 2] }
fn none() -> &mut Array[0] Int { &mut array_empty<Int>() }
fn main() -> Int {
    let r = &ONE;
    (*r).n = 8;
    let old = replace(&mut (*r).n, 9);
    let e = array_replace(&mut (*r).xs, 0usize, 5);
    old +% e
}
