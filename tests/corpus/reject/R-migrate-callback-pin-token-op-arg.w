// corpus.md §5.K.13 R-migrate-callback-pin-token-op-arg ❌ R-Migrate: `run` performs `h.put` after calling a callback that may move the task: the callback's pin judges `h`, and the closure `main` supplies suspends on `WorkStealing` (decision 13690; review probe k11-callback-migrates.w)

//~ ERROR R-Migrate @9
//~ UNCHECKED violation migration
effect E { once op put(x: Rc[heap] Int) -> Int; }
handler H[fr: Free[heap]] for E { once put(x: Rc[heap] Int) cont k { let v = *x; destroy x; resume k(v) } }
fn run[h: E, al: Alloc[heap]](g: fn() -> Unit) -> Int { g(); h.put(rc[al](1)) }
fn main[al: Alloc, fr: Free[heap]]() -> Int {
    with h = H[fr] { with io = WorkStealing { run[h, al](|| -> Unit { io.readable() }) } }
}
