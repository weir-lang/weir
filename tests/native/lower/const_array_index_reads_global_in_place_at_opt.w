// Decision 8930:
// Replaces tests/native.rs `const_array_index_reads_global_in_place_at_opt`.
const TABLE: Array[12] Int = [3, 1, 4, 1, 5, 9, 2, 6, 5, 3, 5, 8];
const NAMES: Array[4] Str = ["left", "right", "top", "bottom"];
fn sum(k: usize) -> Int {
    let s: Int = 0;
    if k < 12usize { for i in 0usize..k { let t = TABLE; s = s +% array_get(&t, i) } } else { () };
    s
}
fn name_len(k: usize) -> usize { if k < 4usize { let t = NAMES; str_len(array_get(&t, k)) } else { 0usize } }
fn main() -> Int { sum(11usize) +% wrap<usize, Int>(name_len(2usize)) }

//> outcome: value 47
//> trace:
