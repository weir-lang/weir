// corpus.md §5.K.13 R-migrate-closure-token-op-arg ❌ R-Migrate: R-migrate-held-token-op-arg with the perform in a closure made before the S edge and called after it: the closure's captured `h`, whose `put` takes an `Rc`, is performed on from the moved strand (decision 13690; review probe k1-closure-local.w)

//~ ERROR R-Migrate @8
//~ UNCHECKED violation migration
effect E { once op put(x: Rc[heap] Int) -> Int; }
handler H[fr: Free[heap]] for E { once put(x: Rc[heap] Int) cont k { let v = *x; destroy x; resume k(v) } }
fn main[al: Alloc portable, fr: Free[heap]]() -> Int {
    with h = H[fr] { with io = WorkStealing { let f = || -> Int { h.put(rc[al](1)) }; io.readable(); f() } }
}
