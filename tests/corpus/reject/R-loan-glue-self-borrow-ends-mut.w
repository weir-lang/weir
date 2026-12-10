// corpus.md §5.S.2 R-loan-glue-self-borrow-ends-mut ❌ R-Loan: in drop glue, a shared borrow `&self` of the whole struct ends a live `&mut *self.r` of what its field borrows; the write through it and the read through `&self` after it are both R-Loan (found by mutation: `held_mut_target`'s `self` arm, decision 7352)
// Drop glue's `self` is a value of the struct, borrowed whole by `&self`; besides its loan of the struct's storage, `&self` takes a shared loan of where a write through the `&mut`s held in it lands (`behind_loan`): through no field of `self`, `held_mut_target` resolves that to `*self` (`self_deps`, what the fields borrow) at an unknown path, which `m`'s loan meets, so `&self` ends `m` (R-Loan clause 14) and the write `*m = 5` is R-Loan. Without that loan only the write's end of `&self`'s loan of the storage is reported, at the read. Unchecked, frozen-referent fires at the read. Neighbour: A-loan-glue-self-borrow-after-mut.
//~ ERROR R-Loan @9
//~ ERROR R-Loan @10
//~ UNCHECKED violation frozen-referent
struct S: destruct { r: &mut Int } drop {
    let m = &mut *self.r;
    let y = &self;
    *m = 5;
    let z = *(*y).r;
}
fn main() -> Int {
    let n = 0;
    let s = S { r: &mut n };
    destroy s;
    n
}
