// corpus.md §5.J R-envelope-inner-glue-pool ❌ R-Envelope: a function passes its capabilities to a generic callee whose `drops` bound destroys a value whose glue hands an op of `c` a callback suspending on `d` (decision 16150)
// The instantiation of `kill` meets the glue's record over `outer`'s own parameters and records it for `outer`'s caller (clause 14), as R-NoReentry clause 7 has its pairs.
//~ ERROR R-Envelope @14
//~ UNCHECKED violation ambient
// --- shared setup ---
effect O { linear op o(f: fn() -> Int within edges {S}) -> Int; }
effect I { linear op i() -> Int; }
handler HO for O shared { linear o(f: fn() -> Int within edges {S}) cont k { let x = f(); resume k(x) } }
handler HI for I shared { linear i() cont k { resume k(3) } }
struct S: destruct { x: Int } drop[c: O shared, d: I] { let v = c.o(|| -> Int { d.i() }); }
fn kill<T: drops {c, d}>[c: O shared, d: I](x: T) -> Unit { destroy x }
fn outer[c: O shared, d: I]() -> Unit { kill<S>[c, d](S { x: 1 }) }
fn main() -> Unit { with a = HO { with b = HI {
    outer[a, b]()
} } }
