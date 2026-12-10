// corpus.md §5.D.1 R-spawn-glue-rc-payload-beside-handle ❌ R-Spawn: a struct's `drop` body hands its `Rc` field beside a borrow into its payload
// Neighbour of R-spawn-state-rc-payload-beside-handle in drop glue: `*self` is typed by the struct (decision 8266).
//~ ERROR R-Spawn @10
//~ UNCHECKED violation noalias
fn g(a: &Rc[heap] Int, b: &Int) -> Int {
    let k = *b;
    let o = replace(&mut (*(*a)), 5);
    k *% 100 +% *b
}
struct S: destruct { h: Rc[heap] Int } drop { let r = g(&self.h, &(*self.h)); () }
fn main[al: Alloc, fr: Free]() -> Int {
    let v1 = rc[al](1);
    let s = S { h: v1 };
    destroy s;
    0
}
