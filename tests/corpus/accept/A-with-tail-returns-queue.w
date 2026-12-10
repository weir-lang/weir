// corpus.md §5.K.17 A-with-tail-returns-queue ✅ `handler T for P { tail a() { event("a") } }`; `let q = with h = T { let q: Queue[Int, once] = queue(); h.a(); q }; drop_empty(q); 1`

// no clause of `T` hands a value to the `with`, so the body may return a queue (no handler-owned value becomes the `with`'s, R-ContCapture). Value 1, trace `a`.
//~ OUTCOME value 1
//~ TRACE a
effect P { tail op a() -> Unit; }
handler T for P { tail a() { event("a") } }
fn main() -> Int { let q = with h = T { let q: Queue[Int, once] = queue(); h.a(); q }; drop_empty(q); 1 }
