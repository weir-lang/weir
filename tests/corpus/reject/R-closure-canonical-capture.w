// corpus.md §5.K.14 R-closure-canonical-capture ❌ W-Move, R-Escape, W-GuardMoved

// A closure depends on the value its canonical guard names, so calling it after `tx` is consumed is R-Escape. (kills `src/check/walk.rs:107:9: delete match arm ExprKind::OnAbort(_, Guard::Canonical(v, _)) in names_in_block`) A closure depends on the value its canonical guard names: calling it after `tx` is consumed is R-Escape (and consuming a capture is W-Move). Since decision 760 the shorthand names `tx` as its block `{ rollback[db](tx) }` does, so the abort inside `f`'s run at `f()`, after `commit` consumed `tx`, is W-GuardMoved too.
//~ ERROR W-GuardMoved @17
//~ ERROR W-Move @17
//~ ERROR R-Escape @19
effect Db { tail op log(m: Str) -> Unit; }
handler DbLog for Db { tail log(m: Str) { event(m) } }
#[on_abort = rollback]
struct Tx: linear {}
fn commit[db: Db](tx: Tx) -> Unit { db.log("commit"); discard tx }
fn rollback[db: Db](tx: Tx) -> Unit { db.log("rollback"); discard tx }
fn parse[t: Throw](x: Int) -> Int { if x < 0 { t.throw("bad input") } else { x } }
fn main[t: Throw]() -> Int {
    with db = DbLog {
        let tx = Tx {};
        let f = || -> Int { parse[t](1) on_abort tx };
        commit[db](tx);
        f()
    }
}
//|         let tx = Tx {};
//|         let f = || -> Int { parse[t](1) on_abort tx };
//|         commit[db](tx);
//|         f()
