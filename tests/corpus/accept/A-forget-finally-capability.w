// corpus.md §5.K A-forget-finally-capability ✅ R-Forget clause 2: a handler with a `finally` and no `destruct` is `forget`; its `finally` runs at the `with`'s end all the same
//~ OUTCOME value 1
//~ TRACE done
effect E { tail op o() -> Int; }
handler H for E { tail o() { 1 } finally { event("done") } }

fn f[c: E]() -> Int { forget c; c.o() }

fn main() -> Int { with c = H { forget c; f[c]() } }
