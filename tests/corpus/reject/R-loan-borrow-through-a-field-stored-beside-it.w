// corpus.md §5.K.208 R-loan-borrow-through-a-field-stored-beside-it ❌ R-Loan: `u.r.p` comes to hold a loan taken through `u.z`, and a write through `u.z` ends it before the read
// Found by breaking the self-hosted check: with a mutant of `judged` (escape.weir) it told otherwise, and no case of a bounded pass showed it.
//~ ERROR R-Loan @9
//~ UNCHECKED violation frozen-referent
struct T: forget { p: &Int }
struct U<R>: forget { r: R, z: &mut &mut Int }
fn main[al: Alloc]() -> Int {
    let x = 1; let c = 3;
    let a = arena[al](); let w = &mut x; let r = alloc_ref(a, T { p: &c }); let u = U<Ref[a] T> { r: r, z: &mut w }; u.r.p = &**u.z; **u.z = 9; *u.r.p
}
