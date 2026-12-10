// corpus.md §5.S.2 R-frozen-whole-struct-field-written ❌ R-Loan: a field of `s` written while a shared borrow of `s` whole is live, then the struct copied whole through the borrow
// The write `s.a = 5` ends `w`'s loan `&s`, whose place it lies in (R-Loan clause 14), so `*w` is R-Loan. Unchecked, the copy `*w` ends its walk at `s`'s slot, whose own stamp is older than `w`; the write stamped the struct it holds in place (`held_stamp`), so the read is frozen-referent naming `s`, in Kernel W's semantics as in the interpreter (decision 6510), its wording pinned by tests/cli.rs `frozen_referent_names_the_storage_written` (decision 6582).
//~ ERROR R-Loan @10
//~ UNCHECKED violation frozen-referent
struct P: forget copy { a: Int, b: Int }
fn main() -> Int {
    let s = P { a: 1, b: 2 };
    let w = &s;
    s.a = 5;
    let v = *w;
    v.b
}
