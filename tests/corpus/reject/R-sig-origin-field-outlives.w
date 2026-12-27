// corpus.md §5.D.1 R-sig-origin-field-outlives ❌ R-Escape: R-sig-origin-field-storage where the storage ends: `get(&h)`, declared `-> &{h.a} Int`, borrows `h`, a local of the block it leaves, though `h` holds a borrow of `k` too (decision 16734)
// The result held what `h` holds, `k`, in place of `h`. Unchecked, borrow-liveness reports the read.
//~ ERROR R-Escape @10
//~ UNCHECKED violation borrow-liveness
struct H: forget { r: &Int, a: Int }
fn get(h: &H) -> &{h.a} Int { &h.a }
fn main() -> Int {
    let k = 1;
    let q = {
        let h = H { r: &k, a: 2 }; get(&h)
    };
    *q
}
