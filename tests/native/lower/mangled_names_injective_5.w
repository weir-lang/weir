// Decision 250: instance, layout and frame names are injective, so `One<Int>` and a struct spelled
// like its mangled name keep distinct layouts.
// Replaces tests/native.rs `mangled_names_injective_differential`.
effect E { fallible op op() -> Int; }
handler F for E { fallible op() { if coin() { abort(5) } else { 1 } } }
effect G { tail op get() -> Int; }
handler F__Int(a: Int, b: Int, c: Int) for G { tail get() { self.a +% self.b +% self.c } }
fn main() -> Int {
    let x = with e = F { e.op() };
    let y = with g = F__Int(10, 20, 30) { g.get() };
    x +% y
}

//> outcome: value 61
//> trace:
