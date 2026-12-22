// A closure destroys through the capabilities in scope where it is written, named in it or not,
// and one nested in another captures through it.
fn twice(f: fn() -> Unit) -> Unit { f(); f() }
fn main[alloc: Alloc]() -> Int {
    let n = 0;
    twice(|| -> Unit {
        let b = new[alloc] (n);
        twice(|| -> Unit { let c = new[alloc] (*b); n = n +% *c +% 1; destroy c });
        destroy b
    });
    n
}
