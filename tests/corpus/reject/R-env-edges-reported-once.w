// corpus.md §5.K.203 R-env-edges-reported-once ❌ R-Envelope: a callback's edges outside its parameter's envelope are reported once, at the call, not again at the closure's own code
// R-Envelope judges the envelope's names and ground atoms through the closure's residual row and its edges with R-Edge's at the call (`check_fn_call` checks the envelope with every edge allowed); `parse[t](x)`, on its own line, is no second site.
//~ ERROR R-Envelope @15
effect Db { tail op log(m: Str) -> Unit; }
handler DbLog for Db { tail log(m: Str) { event(m) } }
fn parse[t: Throw](x: Int) -> Int { if x < 0 { t.throw("bad input") } else { x } }
pub fn with_tx[db: Db any](f: fn(Int) -> Int within edges {S}) -> Int {
    db.log("begin");
    let r = f(1);
    db.log("commit");
    r
}
fn main[t: Throw]() -> Int {
    with db = DbLog {
        with_tx[db](|x: Int| -> Int {
            parse[t](x)
        })
    }
}
