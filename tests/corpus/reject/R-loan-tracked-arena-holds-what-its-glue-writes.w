// corpus.md §5.D.1 R-loan-tracked-arena-holds-what-its-glue-writes ❌ R-Loan: the glue that ending `t` runs writes `x` by the `&mut` that a value in it holds, which `&x` ended
//~ ERROR R-Loan @10
//~ UNCHECKED violation frozen-referent
struct M: destruct { m: &mut Int } drop { *self.m = 5; }
fn main[al: Alloc]() -> Int {
    let x = 1;
    let t = tracked_arena[al]();
    let h = alloc_ref(t, M { m: &mut x });
    let r = &x;
    destroy t;
    *r
}
