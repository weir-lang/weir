// corpus.md §5.K.14 R-rc-moved-twice ❌ W-Move
// `c` moves into `d`, then `destroy[] c` uses the moved value (object-liveness).
//~ ERROR W-Move @8
//~ UNCHECKED violation object-liveness
fn main[al: Alloc, fr: Free]() -> Int {
    let c = rc[al](1);
    let d = c;
    destroy[] c;
    destroy[] d;
    1
}
//| fn main[al: Alloc, fr: Free]() -> Int {
