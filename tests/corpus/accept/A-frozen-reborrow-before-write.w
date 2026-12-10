// corpus.md §5.S.2 A-frozen-reborrow-before-write ✅ value 23: `w = &*v` taken through `v = &h` and read before `*h.r = 22`, neither used after the write
// The neighbour of R-frozen-reborrow-array-ref-after-write (its plain `&*v` form: spikes/r9200-monreborrow/cases/R-frozen-reborrow-after-write.w): `w` keeps `v`'s stamp (decision 9350), but no use of either follows the write, so the monitor sees nothing.
//~ OUTCOME value 23
struct S1: forget { r: &mut Int }
fn main() -> Int {
    let n = 1;
    let h = S1 { r: &mut n };
    let v = &h;
    let w = &*v;
    let a = *(*w).r;
    *h.r = 22;
    a +% *h.r
}
