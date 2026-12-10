// corpus.md §5.K.59 R-closure-store-abort-path ❌ R-Loan: a closure stores a borrow of `*b` into a capture only on a path that then throws
// Where the body exits normally the capture holds neither the store's loan nor its dead generation: it was stored on the abort path, which the caught throw leaves `r` holding, so the summary keeps it live (decision 717). `r` borrows a `P`, which no `Int` local can stand for. Object-liveness monitor. (kills `replace held.contains(&o) || !dead with (held.contains(&o))`, `replace held.contains(&o) || !dead with (held.contains(&o)) && (!dead)`, `replace !dead with dead`, `replace || with && in Checker<'p>::check_closure`, `delete ! in Checker<'p>::check_closure` at src/check/calls.rs:1477)
//~ ERROR R-Loan @18
//~ UNCHECKED violation object-liveness
struct P: forget { x: Int }
handler Catch for Throw { raise throw(m: Str) { () } }
fn main[a: Alloc]() -> Int {
    let b = new[a] P { x: 1 };
    let s = new[a] P { x: 0 };
    let r = &*s;
    with c = Catch {
        let f = |k: Bool| -> Unit {
            if k { let o = replace(&mut r, &*b); forget o; c.throw("x") } else { () }
        };
        f(coin());
    };
    let m = replace(&mut b, new[a] P { x: 2 }); destroy m;
    let v = (*r).x;
    destroy b;
    destroy s;
    v
}
