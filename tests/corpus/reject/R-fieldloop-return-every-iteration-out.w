// corpus.md §5.K.34 R-fieldloop-return-every-iteration-out ❌ R-Init: a field loop whose every iteration returns still carries the return to the function end, where `*o` is uninitialised
// Each iteration of the loop over `P`'s fields returns before `*o = 1`, so the `&out` parameter is not initialised on that path (R-Init); the loop's flow after it is the head's, with the returns it recorded. Unchecked, `main` reads `a` uninitialised. (kills `src/check/expr.rs:1387:25: delete field exits from struct Flow expression in Checker<'p>::check_loop`)
//~ ERROR R-Init @9
//~ UNCHECKED ill-formed
struct P: forget copy { x: Int, y: Int }
fn f(o: &out Int) -> Unit {
    comptime for g in fields<P>() { return () };
    *o = 1
}
fn main() -> Int { let a: Int = uninit; f(&mut a); a }
