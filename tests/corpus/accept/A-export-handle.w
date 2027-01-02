// corpus.md §5.W.27 A-export-handle ✅ R-ExportHandle: a value of a type declared `export "C"` crosses an export as a handle, made by one export, read and changed by others and ended by the one that takes it by value; to Weir code each is a function of values and borrows
// Natively the linked handler calls them by address with the numbers C holds, 0 for `None`: two reads of one value at once, a slot used again under another number; under the interpreter its model says what they answer.
//~ OUTCOME value 383
export "C" struct Tally: destruct { seen: Box[home] Int, last: i32 }
export "C" fn tally_new[a: Alloc[heap]](n: Int) -> Option<Tally[heap]> {
    if n < 0 { return None<Tally[heap]>() } else { () };
    Some<Tally[heap]>(Tally { seen: new[a] (n), last: 0i32 })
}
export "C" fn tally_add(t: &mut Tally[heap], n: i32) -> Unit {
    *t.seen = *t.seen +% from<i32, Int>(n);
    t.last = n
}
export "C" fn tally_sum(a: &Tally[heap], b: &Tally[heap]) -> Int { *a.seen +% *b.seen }
export "C" fn tally_end[a: Alloc[heap]](t: Tally[heap]) -> Int {
    let n = *t.seen +% from<i32, Int>(t.last);
    destroy[a] t;
    n
}
extern "C" fn call_new(f: Ptr[foreign] u8, n: Int) -> u64 with { block } link *f;
extern "C" fn call_add(f: Ptr[foreign] u8, t: u64, n: i32) -> Unit with { block } link *f;
extern "C" fn call_sum(f: Ptr[foreign] u8, a: u64, b: u64) -> Int with { block } link *f;
extern "C" fn call_end(f: Ptr[foreign] u8, t: u64) -> Int with { block } link *f;
effect Host { tail op drive(n: Int) -> Int; }
handler InC for Host link shared {
    tail drive(n: Int) {
        let none = call_new(fn_addr("tally_new"), 0 -% 1);
        let t = call_new(fn_addr("tally_new"), n);
        call_add(fn_addr("tally_add"), t, 2i32);
        let u = call_new(fn_addr("tally_new"), 100);
        let two = call_sum(fn_addr("tally_sum"), t, u) +% call_sum(fn_addr("tally_sum"), t, t);
        let ends = call_end(fn_addr("tally_end"), t) +% call_end(fn_addr("tally_end"), u);
        let again = call_new(fn_addr("tally_new"), 5);
        let other = if again == t { 0 } else { if again == u { 0 } else { 1 } };
        let last = call_end(fn_addr("tally_end"), again);
        if none == 0u64 { two +% ends +% other +% last } else { 0 }
    }
}
handler ByHand for Host model shared {
    tail drive(n: Int) { n +% 102 +% (2 *% (n +% 2)) +% (n +% 104) +% 6 }
}
fn main[h: Host, a: Alloc[heap]]() -> Int {
    let here = match tally_new[a](1) {
        Some(t) => {
            tally_add(&mut t, 1i32);
            let twice = tally_sum(&t, &t);
            twice +% tally_end[a](t)
        },
        None => 0,
    };
    here +% h.drive(40)
}
