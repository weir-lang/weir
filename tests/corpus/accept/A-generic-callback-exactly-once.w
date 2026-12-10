// corpus.md §5.V A-generic-callback-exactly-once ✅ R-Residual
// A callback runs exactly once with no function-linearity mode: the body can consume `x: T` only through `f`, can build the returned `R` only by calling `f`, and `within total` excludes `diverge`, in the callback too (R-Residual clause 2, so `total` admits the `Db` the closure logs through), so skipping `f` (`x`), calling it twice (`f(f(x))`), or never returning (`loop {}`) is rejected. A closure cannot move a captured linear value (R-closure-move-captured); a linearity mode (design.md §13 Open) would let it, and would make this encoding unnecessary.
//~ OUTCOME value 7
effect Db { tail op log(m: Str) -> Unit; }
handler DbLog for Db { tail log(m: Str) { event(m) } }
struct Tx: linear { id: Int }
struct Receipt: linear { id: Int }
fn begin[db: Db](id: Int) -> Tx { db.log("begin"); Tx { id: id } }
fn commit[db: Db](tx: Tx) -> Int { db.log("commit"); let id = tx.id; discard tx; id }
limit total = names only {Db} ground {};
fn run_once<T: linear, R: linear>(f: fn(T) -> R, x: T) -> R within total {
    f(x)
}
fn main() -> Int {
    with db = DbLog {
        let settle = |t: Tx| -> Receipt { let id = commit[db](t); Receipt { id: id } };
        let r = run_once<Tx, Receipt>(settle, begin[db](7));
        let id = r.id;
        discard r;
        id
    }
}
