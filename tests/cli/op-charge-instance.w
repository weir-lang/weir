effect Cell<T> { tail op get() -> T; }
handler C for Cell<Int> { tail get() { 1 } }
effect Other { tail op o() -> Unit; }
limit small = names only {Other} ground {};
fn main() -> Int {
    with c = C { within small { c.get() } }
}
