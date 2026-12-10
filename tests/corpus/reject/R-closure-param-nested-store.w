// corpus.md §5.L.4 R-closure-param-nested-store ❌ W-ClosureBorrow

// A closure nested in a closure stores the outer closure's borrow parameter into the captured `q` (borrow-liveness monitor). The inner closure stores the outer closure's borrow parameter into `q`, which it does not own.
//~ ERROR W-ClosureBorrow @11
//~ UNCHECKED violation borrow-liveness
struct S: forget { r: &Int }
fn apply_arg(g: fn(&Int) -> Int, x: &Int) -> Int { g(x) }
fn apply(f: fn() -> Int) -> Int { f() }
fn h(q: &mut S) -> Int {
    let z = 1;
    apply_arg(|p: &Int| -> Int { apply(|| -> Int { q.r = p; 0 }) }, &z)
}
fn main() -> Int { let a = 1; let s = S { r: &a }; let x = h(&mut s); *s.r }
//| apply_arg(|p: &Int| -> Int { apply(|| -> Int { q.r = p; 0 }) }, &z)
