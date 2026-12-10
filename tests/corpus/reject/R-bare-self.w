// corpus.md §5.K.4 R-bare-self ❌ W-Type

// Handler state is reached only through `self.f`, so `self` alone is not a value.
//~ ERROR W-Type @7
//~ UNCHECKED ill-formed
effect Nop { tail op nop() -> Unit; }
handler H(n: Int) for Nop { tail nop() { let s = self; () } }
fn main() -> Unit { with h = H(1) { h.nop() } }
//| handler H(n: Int) for Nop { tail nop() { let s = self; () } }
