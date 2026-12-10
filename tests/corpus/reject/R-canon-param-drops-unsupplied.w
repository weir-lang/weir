// corpus.md §5.K.203 R-canon-param-drops-unsupplied ❌ R-DropRow: a canonical declaration's parameter bounded `drops {Fs}` is destroyed by its handler, whose installation supplies only `Consume`'s empty row
// (kills `src/check/reflect.rs:1660:17: delete field tparams from struct UnitScope expression in Checker<'p>::canon_glue`; decision 6235) The declaration's glue is checked with its own type parameters in scope (R-Canon clause 11): `DropIt` destroys `P<U>`, whose drop row uses `U`'s `drops` capability `Fs`, which no installation supplies. The mutant checked it with no type parameter in scope, so `U`'s bound was not read and the program was accepted. Static only.
//~ ERROR R-DropRow @9
// --- shared setup ---
effect Fs { tail op close(x: Int) -> Unit; }
effect Consume<Self_> { tail op consume(x: Self_) -> Unit; }
handler DropIt<T> for Consume<T> { tail consume(x: T) { destroy x } }
struct P<U>: destruct { u: U }
canon<U: drops {Fs}> Consume<P<U>> = DropIt<P<U>>;
fn main() -> Int {
    with k = canon Consume<P<Int>> { k.consume(P<Int> { u: 1 }) };
    0
}
