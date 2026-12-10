// corpus.md §5.W.16 A-const-array-int ✅ W-Const: `const` arrays of integers, nested arrays, and one an initialiser builds in a loop (decision 8930)
// An array of a frozen type is frozen (W-Const clause 1), so `ARRIVALS` is an `Array[12] Int`, `GRID` an array of arrays, and `SQUARES` the array its initialiser fills with `array_mut` under the compile-time root; each use is a fresh copy, so writing `t` leaves `ARRIVALS` as it was. Value: the sum of `ARRIVALS` (78), plus the 100 written into `t` and read back less 100, plus `GRID`'s element (1, 2) 6 and `SQUARES`' element 3 (9): 93.
//~ OUTCOME value 93
const ARRIVALS: Array[12] Int = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12];
const GRID: Array[2] Array[3] i32 = [[1i32, 2i32, 3i32], [4i32, 5i32, 6i32]];
const SQUARES: Array[4] usize = {
    let a = array_repeat(0usize, 4usize);
    for i in 0usize..4usize {
        let e = array_mut(&mut a, i);
        *e = i *% i
    };
    a
};
fn main() -> Int {
    let n: Int = 0;
    for i in 0usize..12usize {
        let t = ARRIVALS;
        n = n +% array_get(&t, i)
    };
    let t = ARRIVALS;
    let e = array_mut(&mut t, 0usize);
    *e = 100;
    let first = array_get(&t, 0usize);
    let g = GRID;
    let row = array_get(&g, 1usize);
    let s = SQUARES;
    n -% 100 +% first +% from<i32, Int>(array_get(&row, 2usize)) +% wrap<usize, Int>(array_get(&s, 3usize))
}
//| const ARRIVALS: [i64; 12] = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12];
//| const GRID: [[i32; 3]; 2] = [[1, 2, 3], [4, 5, 6]];
