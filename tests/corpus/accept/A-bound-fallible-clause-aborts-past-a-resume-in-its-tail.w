// corpus.md §5.G A-bound-fallible-clause-aborts-past-a-resume-in-its-tail ✅ the body that `a` resumes may perform `go`, whose clause aborts by `q`, and `a` holds nothing across the `resume`
//~ OUTCOME value 3
effect Fail { fallible op fail() -> Unit; }
handler HF for Fail { fallible fail() { abort(3) } }
effect T { once op a() -> Unit; fallible op go() -> Unit; }
handler W[q: Fail] for T { once a() cont k { resume k(()) } fallible go() { q.fail() } }
fn main() -> Int { with q = HF { with w = W[q] { w.a(); w.go(); 1 } } }
