// corpus.md §5.W.16 A-const-size-of ✅ W-Const, R-Array: `size_of<T>()` and `align_of<T>()` are safe `usize`s of `T`'s layout (`Index::layout`, native code's); a `const` reading them has its value at check time, so it is an array length and a fact term (decision 9610)

// `W` is `u8, u64, u16`: 24 bytes aligned to 8, padding after `a` and `c`; `P` is `align(64)`, (64, 64); `E` holds a `W` after its tag, 32 bytes; `Array[2] Array[3] u16` is 12. `N` is 192 / 24 = 8, so `xs` is the `Array[8] usize` its annotation says, and the proved `array_get(&xs, 7)` entails `7 < N`. In a body `size_of<char>()` is 4, a `usize` with no fact. Value 8 + 64 + 32 + 12 + 1 + 4 = 121.
//~ OUTCOME value 121
struct W: forget copy { a: u8, b: u64, c: u16 }
struct P: forget copy align(64) { a: u8 }
enum E: forget copy { A(W), B }
const N: usize = div[Panic](192usize, size_of<W>());
const AP: usize = align_of<P>();
const SE: usize = size_of<E>();
const SA: usize = size_of<Array[2] Array[3] u16>();
fn main() -> usize {
    let xs: Array[8] usize = array_repeat(1usize, N);
    N +% AP +% SE +% SA +% array_get(&xs, 7usize) +% size_of<char>()
}
//| struct W: copy { a: u8, b: u64, c: u16 }
//| struct P: copy align(64) { a: u8 }
//| enum E: copy { A(W), B }
//| const N: usize = 192 / size_of::<W>();
//| fn main() -> usize {
//|     let xs: [usize; 8] = [1; N];
//|     N +% align_of::<P>() +% size_of::<E>() +% size_of::<[[u16; 3]; 2]>() +% xs[7] +% size_of::<char>()
//| }
