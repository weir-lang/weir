// corpus.md §5.S.7 A-mut-read-under-live-mut ✅ value 6: a place read directly while an `&mut` of it lives: Weir's kept permission (decision 7941; Rust refuses the read)
// A read takes no loan, so `let x = n` ends nothing of `m`'s and `*m = 5` after it is the `&mut`'s own write.
//~ OUTCOME value 6
fn main() -> Int {
    let n = 1;
    let m = &mut n;
    let x = n;
    *m = 5;
    x +% *m
}
