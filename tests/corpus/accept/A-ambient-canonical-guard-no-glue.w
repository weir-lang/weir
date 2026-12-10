// corpus.md §5.K.56 A-ambient-canonical-guard-no-glue ✅ R-Residual: a function within a row without `foreign` calls a helper whose only cleanup is a canonical guard, and which names a struct whose glue calls an extern (decision 680)
// A canonical guard runs the canonical consumer of the guarded value's type, not drop glue: `guarded`'s call-graph edges reach `rollback`, the consumer of the structs it names, and no glue, though it names `Noisy` (R-NoAmbient clause 2), so `rt`'s row holds no `foreign`. `main` supplies a quiet `Panic` handler: the root `Panic` blocks (its row has `block`, decision 5425), which no alias admits. Value 1. (kills `replace && with || in call_graph` at `b.glue && s.drop.is_some()`)
//~ OUTCOME value 1
extern "C" fn log_c(n: Int) -> Int { n }
struct Noisy: destruct { n: Int } drop { log_c(self.n); () }
effect Db { tail op log(m: Str) -> Unit; }
handler DbLog for Db { tail log(m: Str) { event(m) } }
#[on_abort = rollback]
struct Tx: linear {}
fn rollback[db: Db](tx: Tx) -> Unit { db.log("rollback"); discard tx }
fn check[p: Panic](x: Int) -> Int { if x < 0 { p.panic("bad input") } else { x } }
handler CatchPanic for Panic { raise panic(m: Str) { 7 } }
limit quiet = names only {Db, Panic} ground {};
fn guarded[db: Db, p: Panic](x: &Noisy) -> Int {
    let tx = Tx {};
    let n = check[p](x.n) on_abort tx;
    discard tx;
    n
}
fn rt[db: Db, p: Panic](x: &Noisy) -> Int within quiet { guarded[db, p](x) }
fn main() -> Int {
    with p = CatchPanic {
        with db = DbLog { let c = Noisy { n: 1 }; let r = rt[db, p](&c) on_abort { destroy c }; destroy c; r }
    }
}
