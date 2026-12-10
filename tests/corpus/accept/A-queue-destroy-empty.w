// corpus.md §5.K.2 A-queue-destroy-empty ✅ R-Linear

// `drop_empty` consumes a drained queue, and the popped continuation is resumed.
//~ OUTCOME value ()
//~ TRACE back
effect Park { once op park() -> Unit; }
handler Bounce for Park {
    once park() cont k { let q: Queue[Unit, once] = queue(); push(q, k); let j = pop(q); drop_empty(q); resume j(()) }
}
fn main() -> Unit { with p = Bounce { p.park(); event("back") } }
//| once park() cont k { let q: Queue[Unit, once] = queue(); push(q, k); let j = pop(q); drop_empty(q); resume j(()) }
