// corpus.md §5.W.16 A-const-bytes-reclaimed ✅ R-Comptime: storage that dies is freed, so only live bytes count against the memory limit

// 300 iterations each allocate a 1 MiB local that dies at the end of the iteration: 300 MiB in all, more than the 2^28-byte memory limit, but never more than 1 MiB live, so the evaluation ends with its value (decision 569). Value 300.
//~ OUTCOME value 300
const N: Int = {
    let i = 0;
    loop {
        if i == 300 { break i } else { () };
        let b: Array[1048576] u8 = array_repeat(0u8, 1048576);
        i = i +% 1;
    }
};
fn main() -> Int { N }
//|     while i < 300 { let b = [0u8; 1048576]; i = i +% 1; }
