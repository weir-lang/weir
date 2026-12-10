// corpus.md §5.K.13 R-migrate-held-token-op-arg ❌ R-Migrate: `h`'s `once` op `put` takes an `Rc`; performed from the moved `WorkStealing` body, the `Rc` made there crosses to `H`'s clause, which runs where its `with` was entered (decision 13681; review probe g1-op-arg.w)

//~ ERROR R-Migrate @8
//~ UNCHECKED violation migration
effect E { once op put(x: Rc[heap] Int) -> Int; }
handler H[fr: Free[heap]] for E { once put(x: Rc[heap] Int) cont k { let v = *x; destroy x; resume k(v) } }
fn main[al: Alloc, fr: Free[heap]]() -> Int {
    with h = H[fr] { with io = WorkStealing { io.readable(); h.put(rc[al](1)) } }
}
