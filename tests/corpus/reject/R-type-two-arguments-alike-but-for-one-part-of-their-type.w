// corpus.md §5.K.208 R-type-two-arguments-alike-but-for-one-part-of-their-type ❌ W-Type: each call gives two values whose types differ in a length, an element, a pointer's constructor or a count's
// Found by breaking the self-hosted check: with a mutant of `args_of` (same.weir) it told otherwise, and no other case showed it.
//~ ERROR W-Type @13
//~ ERROR W-Type @14
//~ ERROR W-Type @15
//~ ERROR W-Type @16
//~ ERROR W-Type @17
//~ ERROR W-Type @18
//~ ERROR W-Type @19
//~ UNCHECKED outcome
fn two<T>(a: &T, b: &T) -> Int { 0 }
struct S<T>: forget { t: Option<T> }
fn g(a: &Array[2] Int, b: &Array[3] Int) -> Int { two<Array[2] Int>(a, b) }
fn i(a: &Atomic[Int], b: &Atomic[u8]) -> Int { two<Atomic[Int]>(a, b) }
fn j(a: &Mutex[Int], b: &Mutex[Bool]) -> Int { two<Mutex[Int]>(a, b) }
fn k(a: &S<Ptr[heap] Int>, b: &S<Ref[heap] Int>) -> Int { two<S<Ptr[heap] Int>>(a, b) }
fn l(a: &S<Simd[4] i32>, b: &S<Simd[8] i32>) -> Int { two<S<Simd[4] i32>>(a, b) }
fn m(a: &S<Simd[4] i32>, b: &S<Simd[4] u32>) -> Int { two<S<Simd[4] i32>>(a, b) }
fn n(a: &S<Rc[heap] Int>, b: &S<Arc[heap] Int>) -> Int { two<S<Rc[heap] Int>>(a, b) }
fn main() -> Int { 0 }
