// corpus.md §5.T A-take-apart-drop-glue-fields ✅ W-Move clause 3: a struct declaring `drop` taken apart hands each field's obligation to its binder, so a field with glue runs it where its binder is destroyed, and the struct's own glue never runs (value 5, trace `given, in`)
// `give` hands the `In` on, as `Socket::into_fd` hands on its `Fd`; `main` destroys it after `given`.
//~ OUTCOME value 5
//~ TRACE given, in
struct In: destruct { n: Int } drop { event("in") }
struct Out: destruct { a: In, k: Int } drop { event("out") }
fn give(o: Out) -> In {
    match o { Out(a, k) => a }
}
fn main() -> Int {
    let i = give(Out { a: In { n: 5 }, k: 1 });
    event("given");
    let n = i.n;
    destroy i;
    n
}
