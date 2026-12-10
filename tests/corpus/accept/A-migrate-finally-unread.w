// corpus.md §5.O.5 A-migrate-finally-unread ✅ As R-migrate-finally-captures with `G(c: &Int, n: Int)` (a non-portable field that needs no drop) and `finally { let m = self.n; () }`

// `finally` never reads the non-portable field `c`. Value (). As R-migrate-finally-captures where `finally` reads only the portable field `n`: `c` is never touched after the migration.
//~ OUTCOME value ()
effect X { tail op x() -> Unit; }
handler G(c: &Int, n: Int) for X shared { tail x() { () } finally { let m = self.n; () } }
fn main() -> Unit {
    let x = 1;
    with g = G(&x, 2) {
        with io = WorkStealing { io.readable() }
    }
}
