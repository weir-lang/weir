// corpus.md §5.S.2 A-loan-received-on-abort-mm-struct-read-first ✅ value 0: R-loan-received-on-abort-mm-struct's neighbour, `**y` read before the write (decision 7130)
// `y` is dead at the write. Value 0.
//~ OUTCOME value 0
struct S2: forget { r: &mut Int }
effect Fail { raise op fail() -> Unit; }
handler F for Fail { raise fail() { 0 } }
fn f[e: Fail](x: &mut &mut S2) -> Int {
    let y = &(**x).r;
    e.fail() on_abort {
        let z = **y;
        *(**x).r = 5;
    };
    1
}
fn main() -> Int {
    let n = 0;
    let s2 = S2 { r: &mut n };
    let m = &mut s2;
    with e = F { f[e](&mut m) }
}
