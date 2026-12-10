// corpus.md §5.W.16 R-const-noalias-unsafe-ptr-mut ❌ R-Comptime

// The initialiser's `unsafe` blocks make two `&mut`s of one raw slot with `ptr_mut` and hand them to parameters marked `noalias`: `f()` writes the slot through `wr`'s `x` while `g`'s `a` is live, and `g` then reads it through `a`. The checker accepts the program: raw provenance is the `unsafe` code's to keep, and an `&mut` it makes must be unique (design decision 65, core.md §8.24).
// So the `noalias` monitor fires during the evaluation, and names the obligation the `unsafe` code's, not the checker's: R-Comptime at the `const`, with a note at the `unsafe` code, never an internal error. This is round r10450's fuzzer mutant of `R-noalias-unsafe-ptr-mut` with its `let bad` deleted, which the run reported as a checker hole (decisions 10615, 10820). Static only.
// --- shared setup ---
fn wr(x: &mut Int) -> Unit { let y = x; *y = 2 }
fn g(a: &mut Int, f: fn() -> Unit) -> Int { f(); *a }
fn twice[al: Alloc, fr: Free]() -> Int {
    let q = alloc_raw<Int>[al](1usize);
    unsafe { ptr_write(q, 0) };
    let a = unsafe { ptr_mut(q) };
    let b = unsafe { ptr_mut(q) };
    let r = g(a, || -> Unit { wr(b) });
    unsafe { free_raw[fr](q, 1usize) };
    r
}
// --- case ---
//~ ERROR R-Comptime @19
const N: Int = twice[Alloc, Free]();
fn main() -> Int { N }
