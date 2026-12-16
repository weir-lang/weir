// corpus.md §5.Z.1 A-bytes-loop-reclaimed ✅ R-Bytes: a local's bytes are freed when its scope ends

// A loop whose body's 1 MiB local dies every iteration runs 400 iterations, 400 MiB in all: the interpreter frees a value's storage when it dies, so the run holds 1 MiB live and ends with its value instead of exhausting the memory limit (decision 569). Value 400.
//~ OUTCOME value 400
fn main() -> Int {
    let i = 0;
    loop {
        if i == 400 { break i } else { () };
        let b: Array[1048576] u8 = array_repeat(0u8, 1048576);
        i = i +% 1;
    }
}
//|     while i < 400 { let b = [0u8; 1048576]; i = i +% 1; }
