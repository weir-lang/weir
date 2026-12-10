// corpus.md §5.V A-glue-effect-default-instance ✅ R-DropRow
// `Snk for Sink` handles `Sink<Int>` by the default, and the glue's `drop[s: Sink<Int>]` names it explicitly: the checker and the interpreter fill the default before comparing instances (decision 265).
//~ OUTCOME value 0
//~ TRACE three
effect Sink<T: copy = Int> { tail op put(v: T) -> Unit; }
handler Snk for Sink { tail put(v: Int) { if v == 3 { event("three") } else { event("other") } } }
struct Item: destruct { n: Int } drop[s: Sink<Int>] { s.put(self.n) }
fn main() -> Int {
    with s = Snk {
        let i = Item { n: 3 };
        destroy i;
        0
    }
}
