// corpus.md §5.K.26 A-bytes-len-at-max ✅ a `Array[n] u8` at the largest literal length, 1048576, is built and passed by reference (value 1)

// The 1 MiB array is never loaded or stored whole: the native lowering moves it with `llvm.memmove` and passes it `byval`, which LLVM's instruction selection handles.
//~ OUTCOME value 1
fn take(b: &Array[1048576] u8) -> usize { bytes_len(array_view(b)) }
fn main() -> Int {
    let b: Array[1048576] u8 = array_repeat(0u8, 1048576);
    if take(&b) == 1048576usize { 1 } else { 0 }
}
