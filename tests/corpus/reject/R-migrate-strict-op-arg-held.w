// corpus.md §5.K.13 R-migrate-strict-op-arg-held ❌ R-Migrate: `p`, a `strict` handler's token, is held across its own first S edge, and its op `put` takes an `Rc`: the second perform, from the moved strand, hands one made there to the clause, which runs on the `with`'s thread (decision 13681; review probe g3-strict-op-arg.w)

//~ ERROR R-Migrate @8
//~ UNCHECKED violation migration
effect P { once op put(x: Rc[heap] Int) -> Int; }
handler Ps[fr: Free[heap]] for P shared strict { once put(x: Rc[heap] Int) cont k { migrate(); let v = *x; destroy x; resume k(v) } }
fn main[al: Alloc, fr: Free[heap]]() -> Int {
    with p = Ps[fr] { let a = p.put(rc[al](1)); let b = p.put(rc[al](2)); a +% b }
}
