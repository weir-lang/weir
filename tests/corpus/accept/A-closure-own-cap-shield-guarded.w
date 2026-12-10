// corpus.md §5.C A-closure-own-cap-shield-guarded ✅ R-Edge: as R-closure-own-cap-shield-cancel, with `g` guarded at the wait
// The cancelled wait unwinds through the guard (decision 1023; value 0, trace `drop:guard`).
//~ OUTCOME value 0
//~ TRACE drop:guard
struct Guard: destruct {} drop { event("drop:guard") }
handler Cancel[al: Alloc] for Io { once readable() cont k { cancel k; 0 } }
fn run[al: Alloc](f: fn[i: Io]() -> Int) -> Int { with l = Cancel[al] { f[l]() } }
fn main[al: Alloc]() -> Int {
    shield {
        run[al](fn[i: Io] || -> Int { let g = Guard {}; i.readable() on_abort { destroy g }; destroy g; 2 })
    }
}
