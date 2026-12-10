// corpus.md §5.T A-shape-glue-field-write ✅ Drop glue borrows into `self.e`'s payload and writes a field holding no enum
//~ OUTCOME value 0
enum Opt: forget copy { Full(Str), Empty }
struct S: destruct { e: Opt, k: Int } drop {
    match &mut self.e {
        Full(p) => { self.k = 1; event(*p) },
        Empty => (),
    }
}
fn main() -> Int {
    let s = S { e: Full("x"), k: 0 };
    destroy s;
    0
}
