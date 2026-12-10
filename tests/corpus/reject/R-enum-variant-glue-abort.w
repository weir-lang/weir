// corpus.md §5.T R-enum-variant-glue-abort ❌ R-DropRow Core W reports R-Bound (decision 125)
//~ ERROR R-Bound @10
//~ UNCHECKED violation cleanup-escape
struct Bad: destruct { n: Int } drop[t: Throw] { t.throw("glue") }
enum E: destruct { A(Bad), B(Int) }
handler Catch for Throw { raise throw(m: Str) { event("caught") } }
fn main() -> Unit {
    with t = Catch {
        let e = A(Bad { n: 1 });
        t.throw("outer") on_abort { destroy e }
    }
}
