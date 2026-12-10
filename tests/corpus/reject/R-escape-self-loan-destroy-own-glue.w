// corpus.md §5.S.2 R-escape-self-loan-destroy-own-glue ❌ R-Escape: `s.x = &s.a` then `destroy s`, read by `S`'s own glue before any field is destroyed (decision 12631)
// The glue runs on the value moved out of `s`, so even its first read through the loan reads where `s` was (R-Escape clause 4). Unchecked, object-liveness reports it.
//~ ERROR R-Escape @13
//~ UNCHECKED violation object-liveness
struct Leaf: destruct { d: u8 } drop { event("leaf") }
struct S: destruct { a: Leaf, x: &Leaf } drop {
    if self.x.d == 1u8 { event("one") } else { event("other") }
}
fn main() -> Unit {
    let z = Leaf { d: 7u8 };
    let s = S { a: Leaf { d: 1u8 }, x: &z };
    s.x = &s.a;
    destroy s;
    destroy z
}
