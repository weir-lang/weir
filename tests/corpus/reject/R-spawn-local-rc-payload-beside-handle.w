// corpus.md §5.D.1 R-spawn-local-rc-payload-beside-handle ❌ R-Spawn: a local `Rc` handed beside a borrow into its payload
// Control of R-spawn-state-rc-payload-beside-handle: the same call on a local in `main`, rejected before decision 8266 too (R-Spawn clause 15).
//~ ERROR R-Spawn @12
//~ UNCHECKED violation noalias
fn g(a: &Rc[heap] Int, b: &Int) -> Int {
    let k = *b;
    let o = replace(&mut (*(*a)), 5);
    k *% 100 +% *b
}
fn main[al: Alloc, fr: Free]() -> Int {
    let v1 = rc[al](1);
    let r = g(&v1, &(*v1));
    destroy v1;
    r
}
