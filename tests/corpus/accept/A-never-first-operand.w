// corpus.md §5.D.1 A-never-first-operand ✅ W-Type: `!` is below every type, so a built-in's first operand, a `for`'s lower bound and a `par`'s width may be an expression that never returns, as a later operand or the upper bound may
//~ OUTCOME value 41
effect Go { tail op go() -> Unit; }
handler Wide[th: Threads] for Go shared cross {
    tail go() { () }
    finally {
        loop { par[th] k in 0..(break) { event("ran") } }
    }
}
fn sum[p: Panic](x: Int) -> Int { add[p](return 1, x) }
fn both[p: Panic](x: Int) -> Int { mul[p](return x, return 9) }
fn shift[p: Panic](x: u8) -> u8 { shl[p](return x, 9u8) }
fn small(x: Int) -> Int { (return x) +% 9 }
fn lower(n: Int) -> Int { for i in (return n)..3 { event("ran") }; 7 }
fn upto(n: Int) -> Int { for i in 0..(return n) { event("ran") }; 7 }
fn neither(n: Int) -> Int { for i in (return n)..(return 8) { event("ran") }; 7 }
fn main[th: Threads, p: Panic]() -> Int {
    with g = Wide[th] { g.go() };
    let a = sum[p](5) +% both[p](4) +% small(6);
    let b = lower(10) +% upto(8) +% neither(9);
    let c = from<u8, Int>(shift[p](3u8));
    a +% b +% c
}
