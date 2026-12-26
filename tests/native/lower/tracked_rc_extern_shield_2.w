// Replaces tests/native.rs `tracked_rc_extern_shield_differential`.
struct Pair: forget { a: Int, b: Int }
extern "C" fn scale(n: Int) -> Int with {} { n +% n }
extern "C-unwind" fn apply_cb(n: Int, f: fn(Int) -> Int) -> Int { f(n) }
handler Catch for Throw { raise throw(m: Str) { event(m); 50 } }
fn main[al: Alloc[heap], fr: Free[heap]]() -> Int {
    let r = rc[al](Pair { a: 7, b: 8 });
    let s = shield { (*r).a +% (*r).b };
    destroy r;
    let c = scale(s);
    with t = Catch {
        apply_cb(c, |x: Int| -> Int {
            if coin() { t.throw("unwound_across_cu") } else { x +% 1 }
        })
    }
}

//> outcome: value 31
//> trace:
