// corpus.md §5.W.16 R-const-static-array-written ❌ W-Type: an element of a static array is not replaced through a borrow of the array (W-Const clause 7, decision 16000)
// Run without the checker, the store changes what every later use of `T` reads, and is the monitor's where it is made.
//~ ERROR W-Type @9
//~ UNCHECKED violation frozen-referent
// --- shared setup ---
const T: Array[2] Int = [5, 6];
// --- case ---
fn main() -> Int {
    let old = array_replace(&mut T, 0usize, 7);
    let s = &T;
    old +% array_get(s, 0usize)
}
