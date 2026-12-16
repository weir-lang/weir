// corpus.md §5.W.16 R-const-memory ❌ R-Comptime

// Each iteration keeps another 1 MiB byte array alive in an arena that never ends, so the evaluation exhausts the compile-time memory limit, a count of live bytes the compiler fixes (2^28), rather than the machine's memory: the verdict is the same on every machine, and neither `weir check` nor `weir lsp` aborts (decision 569). Static only.
//~ ERROR R-Comptime @6
struct Big: forget { b: Array[1048576] u8 }
const N: Int = {
    let a = arena[Alloc]();
    let i = 0;
    loop {
        let r = alloc_ref(a, Big { b: array_repeat(0u8, 1048576) });
        i = i +% 1;
    }
};
fn main() -> Int { N }
//|     loop { let r = alloc_ref(a, Big { b: [0u8; 1048576] }); i = i +% 1; }
