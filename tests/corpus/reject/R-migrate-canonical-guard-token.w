// corpus.md §5.O.8 R-migrate-canonical-guard-token ❌ R-Migrate: its vehicle suspends on a `WorkStealing` that `main` installs (decision 13640).

// `{ shield { mv.readable() }; t.throw("x") } on_abort tx`, where `Tx`'s canonical consumer `rollback[db: Db]` resolves `db`, an exclusive `DbLog`, at the guard. The abort after the migration runs it on the new thread (migration monitor). `on_abort tx` resolves `rollback`'s `Db` lexically to the exclusive `db`, and the abort after the migration runs it on the new thread.
//~ ERROR R-Migrate @15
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
        let n = { shield { mv.readable() }; t.throw("x") } on_abort tx;
        commit(tx)
    }
} }
