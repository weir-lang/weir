// corpus.md §5.V R-forward-recursion-canon-grows ❌ W-Type: `g` installs `canon Decode<Int>` over its own `Throw` and a `Wrap` of that over its `Decode<Int>`, handing each on to the other's position, so every level is a new instance of both
// Decision 15353 (W-Type clause 13, its capability sentence): a `canon` installation's row capabilities are an instance holding them as a `with`'s are, so `t` reaches `d` through `canon Decode<Int>[t]` and `d` reaches `t` through `Wrap[d]`, a cycle through growing edges, reported at the call.
//~ ERROR W-Type @11
effect Decode<Self_> { fallible op decode(n: usize) -> Self_ row {Throw}; }
handler DecInt[t: Throw] for Decode<Int> { fallible decode(n: usize) { if n == 0usize { t.throw("zero") } else { 1 } } }
canon Decode<Int> = DecInt;
handler Catch for Throw { raise throw(m: Str) { event(m); 1 } }
handler Wrap[d: Decode<Int>] for Throw { raise throw(m: Str) { event(m); d.decode(2usize) } }
fn g[t: Throw, d: Decode<Int>](n: Int) -> Int {
    if n == 0 { d.decode(1usize) } else {
        with h = canon Decode<Int>[t] { with w = Wrap[d] { g[w, h](n -% 1) } }
    }
}
fn main() -> Int { with t = Catch { with h = canon Decode<Int>[t] { g[t, h](3) } } }
