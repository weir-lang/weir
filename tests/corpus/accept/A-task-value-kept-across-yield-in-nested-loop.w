// corpus.md §5.K.207 A-task-value-kept-across-yield-in-nested-loop ✅ R-Held: tasks run a function that keeps seventeen values over two nested loops with a suspension in the inner one, where one grows by a field of an array element
// The self-hosted `asm -O` of round r15753 answered another value, where `asm` and `weir run` agree.
//~ OUTCOME value -39911120394343
effect Tasks { once op yield_now() -> Unit; tail op spawn(f: held fn() -> Unit) -> Unit; }
handler X(s: Slots[Unit, once]) for Tasks shared strict cross {
    once yield_now() cont k { slot_push_ready(self.s, k) }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally { loop { if slot_next(self.s) { let k = slot_take(self.s); resume k(()); slot_done(self.s) } else { break } }; slot_drop(self.s) }
}
struct E24: forget copy { a: Int, b: u32, c: Int }
fn g[t: Tasks portable, pn: Panic portable](p0: Int, p1: Int) -> Int {
    let v1 = p0 +% p0 -% p1;
    let v2 = p0 -% v1 *% v1 *% 939;
    let v3 = p0;
    let v4 = v2 +% p0 +% v1;
    let v5 = 174 -% v1 *% wrap<u8, Int>( 0);
    let v6 = p1 *% v2;
    let v7 = if v3 *% p1 < 596 { 0} else { 0};
    let x8 = array_repeat(E24 { a: v2, b: wrap<Int, u32>(v4), c: v1 }, 3);
    let i9 = 0usize; loop { v1 = rem[pn](v1, 1000) +% div[pn](p0, 1); i9 = i9 +% 1usize; if i9 < 1usize {} else { break } };
    for i11 in 0usize..3usize { for i13 in 0usize..3usize { t.yield_now(); let j16 = rem[pn](i13 +% 7usize, 1); if j16 < 3usize { v2 = v2 +% array_get(&x8, j16).c; } else {}; }; v7 = rem[pn](832 -% v4, 1); v3 = div[pn](v4, 2); };
    p0 *% 1 +% p1 *% 3 +% v1 *% 5 +% v2 *% 7 +% v3 *% 9 +% v4 *% 11 +% v5 *% 13 +% v6 *% 15 +% v7 *% 17 +% array_get(&x8, 0).a
}
fn two[al: Alloc, pn: Panic portable]() -> Int { let u = atomic(0); with t = X(slots[al]()) { t.spawn(|| -> Unit { let q = fetch_add(&u, g[t, pn](74, 3), SeqCst);}); t.spawn(|| -> Unit { let q = fetch_add(&u, g[t, pn](8609, 8), SeqCst);}); }; atomic_load(&u, SeqCst) }
fn main[al: Alloc, pn: Panic portable]() -> Int {
    let z = 0;
    z = z *% 1000003 +% two[al, pn]();
    z
}
