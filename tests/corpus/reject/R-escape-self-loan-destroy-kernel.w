// corpus.md §5.S.2 R-escape-self-loan-destroy-kernel ❌ R-Escape: `s.b = &s.a` then `destroy s`, read by `S`'s own glue, inside Kernel W (decision 12631)
// R-escape-self-loan-destroy-own-glue with `Int` fields, so `KW.check` judges it: the glue runs on the value moved out of `s` and reads `s.a` where `s` was. Unchecked, object-liveness reports the read.
//~ ERROR R-Escape @10
//~ UNCHECKED violation object-liveness
struct S: destruct { a: Int, b: &Int } drop { event("glue"); let k = *self.b; () }
fn main() -> Int {
    let z = 0;
    let s = S { a: 1, b: &z };
    s.b = &s.a;
    destroy s;
    1
}
