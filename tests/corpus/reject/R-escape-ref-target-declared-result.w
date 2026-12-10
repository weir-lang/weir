// corpus.md §5.J R-escape-ref-target-declared-result ❌ R-Escape: a borrow assigned into an arena's `Ref` target, read back by a callee whose result declares `{h}`, leaves its block (decision 11853)
// The declared origin `{h}` carries what the binder of each region `h`'s type names gained (R-Escape clause 2, R-Store clause 3): the arena gained `x` at the store. Accepted by the tip of the attempt before decision 11853, where it carried `h`'s origins alone.
//~ ERROR R-Escape @16
//~ UNCHECKED violation borrow-liveness
struct S: forget copy { r: &Int }
fn get(h: Ref[_] S) -> &{h} Int { h.r }
fn main[al: Alloc]() -> Int {
    let k = 1;
    let b = {
        let x = 5;
        let p = arena[al]();
        let h = alloc_ref(p, S { r: &k });
        h.r = &x;
        let b = get(h);
        destroy p;
        b
    };
    let z = 9;
    *b
}
