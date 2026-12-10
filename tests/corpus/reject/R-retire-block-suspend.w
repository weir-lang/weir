// corpus.md §5.K.3 R-retire-block-suspend ❌ R-Conform

// A linear suspension to an outer handler escapes an inner handler's `with` block and the `tail` clause: the inner handler does not handle `Flush`, so the edge leaves the clause (R-Conform clause 2).
//~ ERROR R-Conform @11
effect Flush { linear op flush() -> Unit; }
handler Flusher for Flush { linear flush() cont k { resume k(()) } }
effect Note { tail op note() -> Unit; }
handler Count(mut n: Int) for Note { tail note() { self.n = self.n +% 1 } }
effect Log { tail op log(m: Str) -> Unit; }
handler Waiting[fl: Flush] for Log shared {
    tail log(m: Str) { with c = Count(0) { c.note(); fl.flush() } }
}
fn main() -> Unit { with fl = Flusher { with l = Waiting[fl] { l.log("x") } } }
//| handler Waiting[fl: Flush]: shared for Log {
//|     tail log(m: Str) { with c = Count(0) { c.note(); fl.flush() } }
//| }
