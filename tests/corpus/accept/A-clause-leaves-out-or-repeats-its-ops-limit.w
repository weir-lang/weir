// corpus.md §5.K.208 A-clause-leaves-out-or-repeats-its-ops-limit ✅ R-Conform clause 9: a clause leaves out the limit and `portable` its op declares on a callback parameter, repeats them, or repeats the limit written out where the op names it, and hands `f` where `within soft` is asked (value 9)
// What a clause leaves out is its op's still (decision 16694).
//~ OUTCOME value 9
limit soft = names only {Alloc, Free} ground {heap, block, halt};
effect Go { tail op go(f: fn() -> Int within soft portable) -> Int; }
handler Out for Go { tail go(f: fn() -> Int) { k(f) } }
handler Same for Go { tail go(f: fn() -> Int within soft portable) { k(f) } }
handler Whole for Go { tail go(f: fn() -> Int within names only {Alloc, Free} ground {heap, block, halt}) { k(f) } }
fn k(f: fn() -> Int within soft) -> Int { within soft { f() } }
fn main() -> Int {
    let a = with g = Out { g.go(|| -> Int { 2 }) };
    let b = with g = Same { g.go(|| -> Int { 3 }) };
    a +% b +% with g = Whole { g.go(|| -> Int { 4 }) }
}
