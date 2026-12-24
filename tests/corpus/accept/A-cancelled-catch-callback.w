// corpus.md §5.D.1 A-cancelled-catch-callback ✅ R-Envelope clause 5: a function may cancel the callback it runs without an `Alloc` and answer any type; what the callback does as cleanup is its caller's to hold it to
// `twice` hands its own callback on; `keep`'s guard waits on nothing it is handed.
//~ OUTCOME value 13
//~ TRACE cut, cut
effect Fail { once op fail() -> Int; }
handler Catch(d: Int) for Fail { once fail() cont k { cancel k; self.d } }
fn catch(d: Int, f: fn[x: Fail any]() -> Int) -> Int { with h = Catch(d) { f[h]() } }
fn twice(f: fn[x: Fail any]() -> Int) -> Int { catch(5, f) +% catch(6, fn[x: Fail any] || -> Int { f[x]() }) }
fn main() -> Int {
    catch(2, fn[x: Fail any] || -> Int { x.fail() +% 1 })
        +% twice(fn[x: Fail any] || -> Int { x.fail() on_abort { event("cut") } })
}
