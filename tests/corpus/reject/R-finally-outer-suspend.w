// corpus.md §5.K.6 R-finally-outer-suspend ❌ R-FFI-Unwind

// `finally`'s S edge through an outer capability joins the `with`'s effect, so the callback may suspend across the foreign frame (foreign-unwind monitor).
//~ ERROR R-FFI-Unwind @14
//~ UNCHECKED violation foreign-unwind
effect Park { linear op park() -> Unit; }
handler P for Park { linear park() cont k { resume k(()) } }
effect Nop { tail op nop() -> Unit; }
handler H[p: Park] for Nop { tail nop() { () } finally { p.park() } }
extern "C-unwind" fn sort_by(n: Int, cmp: fn(Int, Int) -> Int) -> Int { cmp(n, 1) }
fn main() -> Int {
    with p = P {
        let cmp = |a: Int, b: Int| -> Int { with h = H[p] { a -% b } };
        sort_by(2, cmp)
    }
}
//| handler H[p: Park] for Nop { tail nop() { () } finally { p.park() } }
//| let cmp = |a: Int, b: Int| -> Int { with h = H[p] { a - b } }; sort_by(2, cmp)
