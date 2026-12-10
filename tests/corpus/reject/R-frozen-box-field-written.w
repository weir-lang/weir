// corpus.md §5.S.2 R-frozen-box-field-written ❌ R-Loan: a box's field written while a shared borrow of it is live; a box is no handle, so its contents are frozen
// `w = &b.a` borrows into `b`'s box, which `b` owns: the write `b.a = 6` ends the loan (R-Loan clause 15) and `*w` is R-Loan. Unchecked, the walk of `*w` enters the box, storage its one owner reaches, not past a handle (`handle_root`: a region object other than a box), and meets `a` written after `w` was taken: frozen-referent naming a `P`, in Kernel W's semantics as in the interpreter (decision 6510), its wording pinned by tests/cli.rs `frozen_referent_names_the_storage_written` (decision 6582).
//~ ERROR R-Loan @10
//~ UNCHECKED violation frozen-referent
struct P: forget { a: Int, b: Int }
fn main[al: Alloc]() -> Int {
    let b = new[al] P { a: 1, b: 2 };
    let w = &b.a;
    b.a = 6;
    let x = *w;
    destroy b;
    x
}
