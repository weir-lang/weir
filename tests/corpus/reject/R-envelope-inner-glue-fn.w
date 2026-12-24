// corpus.md §5.J R-envelope-inner-glue-fn ❌ R-Envelope: a function destroys, with its own capabilities, a value whose glue hands an op of `c` a callback suspending on `d` (decision 16150)
// The destruction records the glue's record over the function's parameters for its caller (clause 14).
//~ ERROR R-Envelope @13
//~ UNCHECKED violation ambient
// --- shared setup ---
effect O { linear op o(f: fn() -> Int within edges {S}) -> Int; }
effect I { linear op i() -> Int; }
handler HO for O shared { linear o(f: fn() -> Int within edges {S}) cont k { let x = f(); resume k(x) } }
handler HI for I shared { linear i() cont k { resume k(3) } }
struct S: destruct { x: Int } drop[c: O shared, d: I] { let v = c.o(|| -> Int { d.i() }); }
fn mk[c: O shared, d: I]() -> Int { let s = S { x: 1 }; destroy[c, d] s; 1 }
fn main() -> Int { with a = HO { with b = HI {
    mk[a, b]()
} } }
