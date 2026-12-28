// corpus.md §5.V R-envelope-names-only-literal-performs-on-the-canonical-handler ❌ R-Envelope: a callback that may name no op performs one on the canonical handler it is handed to
//~ ERROR R-Envelope @13
//~ UNCHECKED violation effect-row
effect Y { once op y() -> Int; }
handler HY for Y { once y() cont k { resume k(1) } }
effect Ab { fallible op ab() -> Int; }
handler HA for Ab { fallible ab() { abort(7) } }
fn cal[z: Y]() -> Int { z.y() }
effect Tr<Self_> { tail op go(__self: &Self_, f: fn() -> Int within names only {}) -> Unit; tail op ping(__self: &Self_) -> Int; }
handler TrInt for Tr<Int> { tail go(__self: &Int, f: fn() -> Int) { let v = f(); () } tail ping(__self: &Int) { *__self } }
canon Tr<Int> = TrInt;
fn main() -> Int {
    with z = HY { with za = HA { let x = 1; with h = canon Tr<Int> { h.go(&x, || -> Int { h.ping(&x) }); () }; 1 } }
}
