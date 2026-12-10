// corpus.md §5.K.6 R-ffi-suspend-callback ❌ R-FFI-Unwind

// S edges never cross foreign frames, even through `extern "C-unwind"` (foreign-unwind monitor).
//~ ERROR R-FFI-Unwind @12
//~ UNCHECKED violation foreign-unwind
effect Park { linear op park() -> Unit; }
handler P for Park { linear park() cont k { resume k(()) } }
extern "C-unwind" fn sort_by(n: Int, cmp: fn(Int, Int) -> Int) -> Int { cmp(n, 1) }
fn main() -> Int {
    with p = P {
        let cmp = |a: Int, b: Int| -> Int { p.park(); a -% b };
        sort_by(2, cmp)
    }
}
//| extern "C-unwind" fn sort_by(n: Int, cmp: fn(Int, Int) -> Int) -> Int { cmp(n, 1) }
//| with p = P { let cmp = |a: Int, b: Int| -> Int { p.park(); a - b }; sort_by(2, cmp) }
