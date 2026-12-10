// corpus.md §5.C A-closure-recursive-cap-handoff ✅ R-Call: a recursive call hands its own function a fresh closure literal whose `Panic` parameter that activation serves with its own handler, and a mutual recursion does the same: natively each literal is one instance per source literal
// `guard` catches what `f` panics with under its own `CatchPanic`, then recurses with a new literal that captures `n`; `a` and `b` hand each other literals the same way. Natively a function instance is specialised to the literal its callback parameter is handed; the literal `guard` makes is the same template in every instance of `guard` (one per source literal and lowering context), so the recursive call reaches the instance already made, and the literal runs under the callee's handler as the interpreter runs it (decision 1780; before, the recursive call took the literal as an indirect callback and the program left the native slice). Value 18 + 150, trace `outer, inner, outer, from-a, from-a`.
//~ OUTCOME value 168
//~ TRACE outer, inner, outer, from-a, from-a
handler CatchPanic<T: linear> for Panic { raise panic(m: Str) { event(m); Err<T, Str>(m) } }

fn guard(f: fn[p: Panic]() -> Int, n: Int) -> Int {
    let s = with h = CatchPanic<Int> { Ok<Int, Str>(f[h]()) };
    let v = match s { Ok(x) => x, Err(m) => 7 };
    if n > 0 {
        v +% guard(fn[p: Panic] || -> Int { if n == 2 { p.panic("inner") } else { n } }, n -% 1)
    } else {
        v
    }
}

fn a(f: fn[p: Panic]() -> Int, n: Int) -> Int {
    let s = with h = CatchPanic<Int> { Ok<Int, Str>(f[h]()) };
    let v = match s { Ok(x) => x, Err(m) => 7 };
    if n > 0 { v +% b(fn[p: Panic] || -> Int { p.panic("from-a") }, n -% 1) } else { v }
}

fn b(f: fn[p: Panic]() -> Int, n: Int) -> Int {
    let s = with h = CatchPanic<Int> { Ok<Int, Str>(f[h]()) };
    let v = match s { Ok(x) => x, Err(m) => 70 };
    if n > 0 { v +% a(fn[p: Panic] || -> Int { 3 }, n -% 1) } else { v }
}

fn main() -> Int {
    let g = guard(fn[p: Panic] || -> Int { p.panic("outer") }, 3);
    g +% a(fn[p: Panic] || -> Int { p.panic("outer") }, 3)
}
