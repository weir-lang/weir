// corpus.md §5.K.33 A-destroy-caps-recursive-enum ✅ R-DropRow: `destroy[caps]` of a recursive enum gives every payload's glue, the nested occurrence's included, the pool `caps`
// `L`'s first field is a `Box[home] L`: an enum has no destructor of its own, so `G`'s drop, at either depth, takes its `Free` from `[s.free]` (R-DropRow clause 9, decision 1122; until then the nested glue resolved lexically). Value ().
//~ OUTCOME value ()
struct G: destruct { n: Int } drop[f: Free] { () }
enum L: destruct { Cons(Box[home] L, G), Nil }
fn main[al: Alloc]() -> Unit {
    let s = arena[al]();
    let e = with s { Cons(new[s.alloc] Nil, G { n: 1 }) };
    destroy[s.free] e
}
