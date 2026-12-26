// corpus.md §5.K.208 R-conform-a-linear-clause-that-cancels-in-a-branch ❌ R-Conform: the `linear` clause of `park` cancels `k` in one branch, which is a fault of the clause; what the cancelled continuation's guard would run through `n` asks no frame of `H`
// Found by breaking the self-hosted check: with a mutant of `cancelled` (cancelled.weir) it told otherwise, and no other case showed it.
//~ ERROR R-Conform @8
//~ UNCHECKED outcome
effect P { once op park() -> Unit; linear op note() -> Unit; }
effect N { linear op ping() -> Unit; }
handler H(mut first: Bool) for P shared {
    linear park() cont k { if self.first { cancel k; () } else { resume k(()) } }
    linear note() cont k { resume k(()) }
}
handler Fw[c: P] for N shared { linear ping() cont k { c.note(); resume k(()) } }
fn main() -> Unit { with c = H(true) { with n = Fw[c] { c.park() on_abort { n.ping() }; } } }
