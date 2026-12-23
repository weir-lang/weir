// corpus.md §5.W.16 R-const-borrow-copy-escapes ❌ R-Escape: a by-value use of a `const` is a copy of its own, so a borrow of the local or temporary holding it ends with it, and so does one of a literal that names a local (W-Const clause 7, decision 16000)
// `copy` borrows the local, `part` a view of a field of it, `mixed` an array one of whose elements is a parameter. Only `&C` itself is the static's. Run without the checker, `copy`'s borrow is read after its local ended.
// --- shared setup ---
struct One: forget copy { n: Int, xs: Array[2] Int }
const ONE: One = One { n: 7, xs: [1, 2] };
// --- case ---
//~ ERROR R-Escape @11
//~ ERROR R-Escape @12
//~ ERROR R-Escape @13
//~ UNCHECKED violation borrow-liveness
fn copy() -> &One { let o = ONE; &o }
fn part() -> &Slice Int { let o = ONE; array_view(&o.xs) }
fn mixed(k: Int) -> &Array[2] Int { let a = [1, k]; &a }
fn main() -> Int {
    let c = copy();
    let m = mixed(3);
    (*c).n +% array_get(m, 1usize)
}
