// corpus.md §5.L.5 R-migrate-through-clause-callee ❌ R-Bound (decision 120: `work`'s bound is `c: Act any`, which the migrating capability does not satisfy)

// The perform is in `work[c: Act]`, instantiated with a capability whose signature migrates (migration monitor). As R-migrate-through-clause, with the perform in a helper: its summary migrates because the capability supplied for `c` does.
//~ ERROR R-Bound @10
//~ UNCHECKED violation migration
effect Act { once op op() -> Unit; }
handler H[io: Io] for Act shared { once op() cont k { io.readable() on_abort { cancel k }; resume k(()) } }
fn work[c: Act, alloc: Alloc, fr: Free]() -> Unit { let r = rc[alloc](5); c.op() on_abort { destroy r }; let y = *r; destroy r; () }
fn main[alloc: Alloc, fr: Free]() -> Unit {
    with io = WorkStealing { with c = H[io] { work[c, alloc, fr]() } }
}
