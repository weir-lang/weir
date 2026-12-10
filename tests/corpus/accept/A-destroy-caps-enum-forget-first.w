// corpus.md §5.K.33 A-destroy-caps-enum-forget-first ✅ R-DropRow: `destroy[caps]` of an enum is a pool for the active payload's glue, past a variant whose payload has no drop
// `E`'s first payload `S` has no drop; the active `B`'s `G` takes `s.free`, the only `Free` here, from the pool (R-DropRow clause 9, decision 1122). Value ().
//~ OUTCOME value ()
struct S: forget { n: Int }
struct G: destruct { n: Int } drop[f: Free] { () }
enum E: destruct { A(S), B(G) }
fn main[al: Alloc]() -> Unit {
    let s = arena[al]();
    let e = B(G { n: 1 });
    destroy[s.free] e
}
