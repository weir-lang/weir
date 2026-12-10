// corpus.md §5.O.7 R-spawn-extern-callback-child-suspends ❌ R-FFI-Unwind

// As A-spawn-extern-callback-child-starts-inside with `kk` bound outside `call_c`, the child replaced by a plain call (the `Nursery` was a vehicle): the callback's `once` op on `kk` takes an A and an S edge across the extern's frame, which R-Perform clause 1 charges to the callback (decision 472). Foreign-unwind monitor.
//~ ERROR R-FFI-Unwind @10
//~ UNCHECKED violation foreign-unwind
effect Y { once op y() -> Unit; }
handler K for Y shared { once y() cont k { resume k(()) } }
fn main() -> Int {
    with kk = K {
        call_c(0, |a: Int| -> Int {
            kk.y();
            with w = K { w.y() };
            a
        })
    }
}
extern "C" fn call_c(n: Int, cb: fn(Int) -> Int) -> Int { cb(n) }
