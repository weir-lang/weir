// A closure value a block-like expression's tail is (a block, `unsafe`, `shield`, region
// activation, `with`, a canonical installation) is that literal (W-FnValue, carried as the checker
// carries it): a call of the binding it initialises, or of the callback it is passed as, runs the
// literal's function, stepped where it suspends (seed 468: a `once` clause performed through a
// closure returned from a block segfaulted, called as a plain function).
// Replaces tests/native.rs `closure_value_out_of_block_differential`.
struct S: forget { r: &Int }
effect Hold { once op hold(x: &Int) -> Int; }
effect L { linear op l() -> Int; }
effect T { tail op t() -> Int; }
handler H for Hold { once hold(x: &Int) cont k { let v = *x; resume k(v +% 1) } }
handler HL for L { linear l() cont k { resume k(5) } }
handler HT for T { tail t() { 9 } }
handler Can[al: Alloc] for Io {
    once readable() cont k { if coin() { event("cancel"); cancel k; 0 } else { resume k(()) } }
}
fn apply(f: fn() -> Int) -> Int { f() }

effect Eq<Self_> { tail op eq(__self: &Self_, o: &Self_) -> Bool; }
handler EqInt for Eq<Int> { tail eq(__self: &Int, o: &Int) { *__self == *o } }
canon Eq<Int> = EqInt;
fn main() -> Int { let b = 3; with c = H { let g = || -> Int { c.hold(&b) }; let f = with h = canon Eq<Int> { g }; let k = with h = canon Eq<Int> { || -> Int { c.hold(&b) } }; f() +% apply(f) +% k() } }

//> outcome: value 12
//> trace:
