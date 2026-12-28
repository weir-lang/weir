// corpus.md §5.W.3 R-name-assigned-in-a-loop-over-a-struct-of-structs ❌ W-Name: the prover ends on a loop that gives `x.a` a value of no known type and then reads a field of it, whose path it had made longer at each turn
//~ ERROR W-Name @13
struct In: forget copy { u: Int, v: Int }
struct S: forget { p: &Int, w: &mut In }
struct D: forget { a: S, b: S }
fn snd(d: D) -> S { match d { D(a, b) => b } }
fn f(c: Bool, x: &mut D) -> Int {
    loop {
        x.a.p = x.b.p;
        loop {
            if c { break } else { };
            // `y` is not in scope.
            x.a = snd(y);
            x.a.p = x.a.p;
            x = x
        }
    }
}
fn main() -> Int { 0 }
