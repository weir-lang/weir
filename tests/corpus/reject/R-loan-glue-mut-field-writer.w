// corpus.md §5.S.2 R-loan-glue-mut-field-writer ❌ R-Loan: R-loan-state-mut-field-writer in drop glue: `SG`'s field `m: &mut Int` handed to a writer, by `&mut self.m` and in a holder struct, while `&*self.m` is live (hole 7690)
// Glue's `self` is the struct it destroys, which holds the `&mut` its field is: the call and the handing write `*self`. Unchecked, frozen-referent fires at the first read.
//~ ERROR R-Loan @12
//~ ERROR R-Loan @15
//~ UNCHECKED violation frozen-referent
struct Hd: forget { m: &mut &mut Int }
fn set(m: &mut &mut Int) -> Unit { **m = 5 }
fn wh(h: Hd) -> Unit { set(h.m) }
struct SG: destruct { m: &mut Int } drop {
    let s = &*self.m;
    set(&mut self.m);
    let a = *s;
    let t = &*self.m;
    wh(Hd { m: &mut self.m });
    let b = *t;
}
fn main() -> Int {
    let n = 0;
    let g = SG { m: &mut n };
    destroy g;
    n
}
