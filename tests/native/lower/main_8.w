// Replaces tests/native.rs `main`.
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

fn sum(n: Int) -> Int { let a = n +% 1; let b = a +% 2; b +% 3 }
fn main() -> Int { let b = 3; let q = 11; let f = with d = HT { d.t(); || -> Int { b +% q } }; let z = sum(5) +% sum(7); let y = with e = HT { e.t() +% sum(1) }; f() +% apply(f) +% z +% y }

//> outcome: value 68
//> trace:
