// corpus.md §5.T A-match-abort-in-arm-guarded ✅ A linear payload bound by `match` is guarded across an abort in the arm
//~ OUTCOME unwind "err"
//~ TRACE rollback
#[on_abort = rollback]
struct Tok: linear { n: Int }
fn rollback(t: Tok) -> Unit { event("rollback"); discard t }
enum E: linear { A(Tok), B }
fn main[t: Throw]() -> Int {
    let e = A(Tok { n: 1 });
    match e { A(tok) => { t.throw("err") on_abort tok; discard tok; 1 }, B => 0 }
}
