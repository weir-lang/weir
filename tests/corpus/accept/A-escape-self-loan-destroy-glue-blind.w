// corpus.md §5.S.2 A-escape-self-loan-destroy-glue-blind ✅ trace seven, leaf: `s.r = &s.a.d` then `destroy s`, where no glue that runs can see a borrow (decision 12631)
// Only `Leaf`'s glue runs, and `Leaf` holds no borrow (R-Loan clause 1's drop check), so moving `s` into its destruction reads nothing through the loan (R-Escape clause 4).
//~ TRACE seven, leaf
struct Leaf: destruct { d: u8 } drop { event("leaf") }
struct S: destruct { a: Leaf, r: &u8 }
fn main() -> Unit {
    let z = 1u8;
    let s = S { a: Leaf { d: 7u8 }, r: &z };
    s.r = &s.a.d;
    if *s.r == 7u8 { event("seven") } else { event("other") };
    destroy s
}
