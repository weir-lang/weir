// corpus.md §5.D.1 R-cancelled-catch-callback ❌ R-Envelope clause 5: a callback a function runs under a handler that cancels it, with no `Alloc` for a clause its cleanup runs or an answer other than `()`, may not suspend on that capability as cleanup
// The callee's `with` keeps its callback quiet, and so does one that hands its own on, by name or in a closure.
//~ ERROR R-Envelope @16
//~ ERROR R-Envelope @17
//~ ERROR R-Envelope @18
//~ ERROR R-Envelope @19
effect Fail { once op fail() -> Int; linear op wait() -> Unit; }
handler Catch(d: Int) for Fail { once fail() cont k { cancel k; self.d } linear wait() cont k { resume k(()) } }
fn catch(d: Int, f: fn[x: Fail any]() -> Int) -> Int { with h = Catch(d) { f[h]() } }
fn on(f: fn[x: Fail any]() -> Int) -> Int { catch(6, f) }
fn within(f: fn[x: Fail any]() -> Int) -> Int { catch(6, fn[y: Fail any] || -> Int { f[y]() }) }
fn guarded[e: Fail]() -> Int { e.fail() on_abort { e.wait() } }

fn main() -> Int {
    let n = 0;
    n = n +% catch(5, fn[x: Fail any] || -> Int { x.fail() on_abort { x.wait() } });
    n = n +% on(fn[x: Fail any] || -> Int { x.fail() on_abort { x.wait() } });
    n = n +% within(fn[x: Fail any] || -> Int { x.fail() on_abort { x.wait() } });
    n = n +% catch(5, fn[x: Fail any] || -> Int { guarded[x]() });
    n
}
