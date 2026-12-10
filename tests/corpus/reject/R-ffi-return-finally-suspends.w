// corpus.md §5.U R-ffi-return-finally-suspends ❌ R-FFI-Unwind
//~ ERROR R-FFI-Unwind @14
//~ UNCHECKED violation foreign-unwind

// A callback passed to `extern "C-unwind"` executes `return a - b` across `with h = H[p]`, whose `finally` suspends on `p.park()`: `finally`'s S edge joins the closure's effect and is rejected by R-FFI-Unwind.
effect Park { linear op park() -> Unit; }
handler P for Park { linear park() cont k { resume k(()) } }
effect Nop { tail op nop() -> Unit; }
handler H[p: Park] for Nop { tail nop() { () } finally { p.park() } }
extern "C-unwind" fn sort_by(n: Int, cmp: fn(Int, Int) -> Int) -> Int { cmp(n, 1) }
fn main() -> Int {
    with p = P {
        let cmp = |a: Int, b: Int| -> Int { with h = H[p] { return a -% b } };
        sort_by(2, cmp)
    }
}
