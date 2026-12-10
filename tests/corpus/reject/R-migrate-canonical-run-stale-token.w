// corpus.md §5.K.59 R-migrate-canonical-run-stale-token ❌ R-Migrate: a canonical guard written after a migration point resolves its consumer's capability to a token left behind Its vehicle suspends on a `WorkStealing` that `main` installs (decision 13640).
// `rollback[db]` resolves `db`, an exclusive `DbLog`, at the guard; the guard is written after the `WorkStealing` suspension, so `db` was left behind there and the abort runs the consumer on the new thread (R-Migrate, reported at the migration point). Unchecked, the migration monitor fires. (kills `delete self.stale_use(ctx, state,...caps.clone(), vspan, &how); [stmt.delete_call]`)
//~ ERROR R-Migrate @14
//~ UNCHECKED violation migration
effect Db { tail op log(m: Str) -> Unit; }
handler DbLog(tag: Int) for Db { tail log(m: Str) { event(m) } }
#[on_abort = rollback]
struct Tx: linear {}
fn rollback[db: Db](tx: Tx) -> Unit { db.log("rollback"); discard tx }
fn commit(tx: Tx) -> Unit { discard tx }
fn main[t: Throw]() -> Unit { with mv = WorkStealing {
    with db = DbLog(0) {
        let tx = Tx {};
        shield { mv.readable() };
        let n = t.throw("x") on_abort tx;
        commit(tx)
    }
} }
