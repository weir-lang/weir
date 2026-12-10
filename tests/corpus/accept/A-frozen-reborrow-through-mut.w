// corpus.md §5.S.2 A-frozen-reborrow-through-mut ✅ value 22: `w = &*m` taken through `m = &mut h` after `*(*m).r = 22` wrote through it, then `*(*w).r`
// The neighbour of R-frozen-reborrow-array-ref-after-write (its plain `&*v` form: spikes/r9200-monreborrow/cases/R-frozen-reborrow-after-write.w) through an `&mut` parent, which may write: a walk through `m` enters no frozen zone, so `w` takes the run's stamp, after the write (decision 9350).
//~ OUTCOME value 22
struct S1: forget { r: &mut Int }
fn main() -> Int {
    let n = 1;
    let h = S1 { r: &mut n };
    let m = &mut h;
    *(*m).r = 22;
    let w = &*m;
    *(*w).r
}
