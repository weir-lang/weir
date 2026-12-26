// Replaces tests/native.rs `RECURSIVE_GUARD_CAPTURING`.
handler CatchPanic<T: linear> for Panic { raise panic(m: Str) { event(m); Err<T, Str>(m) } }
fn guard(f: fn[p: Panic]() -> Int, n: Int) -> Int {
    let s = with h = CatchPanic<Int> { Ok<Int, Str>(f[h]()) };
    let v = match s { Ok(x) => x, Err(m) => 7 };
    if n > 0 { v +% guard(fn[p: Panic] || -> Int { f[p]() +% 1 }, n -% 1) } else { v }
}
fn main() -> Int { guard(fn[p: Panic] || -> Int { p.panic("outer") }, 2) }

//> outcome: value 21
//> trace: outer, outer, outer
