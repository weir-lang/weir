// corpus.md §5.W.16 A-const-array-str ✅ W-Const: `const` arrays of `Str` (decision 8930)
// A `Str` owns no storage, so an array of them is frozen (W-Const clause 1): `NAMES` and `GROUND_NAMES` are name tables a counted loop reads by index. Value: the lengths of `NAMES` (4 + 5 + 3 + 6 = 18) plus `GROUND_NAMES`' element 6's (5): 23.
//~ OUTCOME value 23
const NAMES: Array[4] Str = ["left", "right", "top", "bottom"];
const GROUND_NAMES: Array[7] Str = ["sand", "grass", "rock", "water", "snow", "ice", "swamp"];
fn main() -> Int {
    let n: Int = 0;
    for i in 0usize..4usize {
        let t = NAMES;
        n = n +% wrap<usize, Int>(str_len(array_get(&t, i)))
    };
    let g = GROUND_NAMES;
    n +% wrap<usize, Int>(str_len(array_get(&g, 6usize)))
}
//| const NAMES: [Str; 4] = ["left", "right", "top", "bottom"];
//| const GROUND_NAMES: [Str; 7] = ["sand", "grass", "rock", "water", "snow", "ice", "swamp"];
