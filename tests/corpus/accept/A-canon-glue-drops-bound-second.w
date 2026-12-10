// corpus.md §5.K.168 A-canon-glue-drops-bound-second ✅ R-DropRow: a canonical handler's `drops {lg}` bound names the second of its row capabilities, which runs `Q`'s glue (trace `log`, value 0)
// Decision 3185 (kills `reflect.rs` `canon_glue`'s `*n == p.name` → `!=`, decision 2620): the declaration checks `Q`'s glue against the capabilities the bound names, here `lg` and not `o`; the mutant took the others and reported R-DropRow at the `canon`.
//~ OUTCOME value 0
//~ TRACE log
effect Lg { tail op log() -> Unit; }
effect Ot { tail op ot() -> Unit; }
handler Ev for Lg { tail log() { event("log") } }
handler Nop for Ot { tail ot() { () } }
effect Consume<Self_> { tail op consume(x: Self_) -> Unit row { Ot, Lg }; }
handler DropIt<T: drops {lg}>[o: Ot, lg: Lg] for Consume<T> { tail consume(x: T) { destroy[lg] x } }
struct Q: destruct {} drop[l: Lg] { l.log() }
canon Consume<Q> = DropIt<Q>;
fn main() -> Int {
    with o = Nop {
        with l = Ev {
            with h = canon Consume<Q>[o, l] { h.consume(Q {}) }
        }
    };
    0
}
