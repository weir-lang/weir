// corpus.md §5.B R-tx-fallible-alloc ❌ R-Edge(A) via R-Call

// --- shared setup ---
effect Db { tail op log(m: Str) -> Unit; }
handler DbLog for Db { tail log(m: Str) { event(m) } }
#[on_abort = rollback]
struct Tx: linear {}
fn begin[db: Db]() -> Tx { db.log("begin"); Tx {} }
fn commit[db: Db](tx: Tx) -> Unit { db.log("commit"); discard tx }
fn rollback[db: Db](tx: Tx) -> Unit { db.log("rollback"); discard tx }
fn parse[t: Throw](x: Int) -> Int { if x < 0 { t.throw("bad input") } else { x } }
struct V: forget { x: Int }
handler Fallible[up: Alloc] for Alloc region up {
    fallible alloc(l: Layout) { if l.size > 0usize { abort(()) } else { up.alloc(l) } } tail free(p: Mem[_]) { up.free(p) } tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) }
}
// --- case ---
// R-Call: `f`'s declared kind for `alloc` is `fallible`.
//~ ERROR R-Edge @24
//~ UNCHECKED violation linear
fn main[alloc: Alloc]() -> Unit {
    with db = DbLog {
        with f = Fallible[alloc] {
            let tx = begin[db]();
            let v = new[f] V { x: 1 };
            destroy v;
            commit[db](tx)
        }
    }
}
//| with fallible(heap) { let tx = db.begin(); v.push(1); tx.commit(); }
