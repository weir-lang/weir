// corpus.md §5.D.1 A-loan-tracked-arena-ended-before-what-its-glue-wrote-is-read ✅ the glue that ending `t` runs writes `x`, which is read once `t` has ended
//~ OUTCOME value 5
struct M: destruct { m: &mut Int } drop { *self.m = 5; }
fn main[al: Alloc]() -> Int {
    let x = 1;
    let t = tracked_arena[al]();
    let h = alloc_ref(t, M { m: &mut x });
    destroy t;
    x
}
