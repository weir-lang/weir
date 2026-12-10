// corpus.md §5.K.158 A-with-finally-return-clause-abort ✅ R-OnAbort: the control-conformance oracle holds a `return`'s `finally` whose perform runs a clause that aborts past its `with`
// The mutation fuzzer's finding (seed 20261600, mutant 1107004 of A-with-finally-held-shared-sched, `splice-stmt`): `return 0` runs `Gm`'s `finally`, whose `e.y()` suspends in `K`'s clause; when the executor cancels it, the clause's guard cancels the body, which ends `K`'s `with`, and the abort goes on across it from the `with`. The check took that abort to `K` on the `return`'s path and dropped it there, so it never ran `K`'s exit for it (`unconformed[finally]`). Value 0 on the default path; the executor's cancel halts.
//~ OUTCOME value 0
effect Y { once op y() -> Unit; }
handler K[io: Io] for Y shared { once y() cont k { io.readable() on_abort { cancel k }; resume k(()) } }
effect Xe { tail op x() -> Unit; }
handler Gm[e: Y] for Xe shared { tail x() { () } finally { e.y() } }
fn main() -> Int {
    with io = LocalExecutor {
        with kk = K[io] {
            with g = Gm[kk] {
                return 0;
                ()
            }
        }
    };
    0
}
