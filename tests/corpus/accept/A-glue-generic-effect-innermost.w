// corpus.md §5.V A-glue-generic-effect-innermost ✅ R-DropRow
// `Ctx::cap_for_effect` and the interpreter's `cap_by_effect` compare instantiated effect keys (`Sink<T>`): destroying `Item<Int>` resolves `Sink<Int>` even when an inner `Sink<Str>` handler is in scope.
//~ OUTCOME value ()
//~ TRACE int
effect Sink<T> { tail op put(x: T) -> Unit; }
handler IntSink for Sink<Int> { tail put(x: Int) { event("int") } }
handler StrSink for Sink<Str> { tail put(x: Str) { event("str") } }
struct Item<T: copy>: destruct { v: T } drop[s: Sink<T>] { s.put(self.v) }
fn main() -> Unit {
    with si = IntSink {
        with ss = StrSink {
            let x = Item<Int> { v: 42 };
            destroy x
        }
    }
}
