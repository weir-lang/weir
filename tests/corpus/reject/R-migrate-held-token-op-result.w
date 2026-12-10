// corpus.md §5.K.13 R-migrate-held-token-op-result ❌ R-Migrate: `h`'s `once` op `get` answers an `Rc`; performed from the moved `WorkStealing` body, the `Rc` `H`'s clause makes on its `with`'s thread crosses to the moved strand (decision 13681; review probe g2-op-result.w)

//~ ERROR R-Migrate @8
//~ UNCHECKED violation migration
effect E { once op get() -> Rc[_] Int; }
handler H[al: Alloc] for E { once get() cont k { resume k(rc[al](1)) } }
fn main[al: Alloc, fr: Free[heap]]() -> Int {
    with h = H[al] { with io = WorkStealing { io.readable(); let r = h.get(); let v = *r; destroy r; v } }
}
