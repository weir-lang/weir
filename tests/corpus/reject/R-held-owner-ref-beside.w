// corpus.md §5.K.4 R-held-owner-ref-beside ❌ R-Escape: a `Ref` into an arena beside the place that may hold the struct owning it: a value whose type names both depends on the arena, whatever that place holds
// The check left out each region an owned struct in the type was homed in, so the `Ref` outlived the arena: where the struct is only a type argument, where the field is `None` or overwritten, in an enum of either, and where the struct and the part beside it hold the same type, or a part homed elsewhere does (decision 15985). A struct alone in its wrapper takes its region along (A-owned-struct-wrapped-dropped).
//~ ERROR R-Escape @29
//~ ERROR R-Escape @36
//~ ERROR R-Escape @37
//~ ERROR R-Escape @38
//~ ERROR R-Escape @45
//~ ERROR R-Escape @54
//~ ERROR R-Escape @55
//~ ERROR R-Escape @66
//~ ERROR R-Escape @67
//~ ERROR R-Escape @68
//~ UNCHECKED violation region-liveness
struct Q: forget copy { x: Int }
struct Own: forget { h: Option<Ref[home] Q>, a: Arena }
struct Ph<X, Y>: forget { y: Y }
struct Memo<X, Y>: forget { best: Y, all: Option<X> }
enum Ei: forget { Keep(Own), Look(Ref[home] Q) }
struct Cur: forget { r: Ref[home] Q }
struct Has: forget { c: Cur[home], a: Arena }
struct View: forget { c: Cur[home] }
struct Both: forget { all: Option<Has[home]>, best: View[home] }
fn phantom[al: Alloc]() -> Int {
    let s = arena[al]();
    let r = alloc_ref(s, Q { x: 9 });
    let o = Own { h: None<Ref[s] Q>(), a: s };
    let e = Ph<Own[s], Ref[s] Q> { y: r };
    destroy o;
    (*e.y).x
}
fn overwritten[al: Alloc]() -> Int {
    let s = arena[al]();
    let r = alloc_ref(s, Q { x: 9 });
    let o = Own { h: None<Ref[s] Q>(), a: s };
    let t = Memo<Own[s], Ref[s] Q> { best: r, all: Some<Own[s]>(o) };
    t.all = None<Own[s]>();
    (*t.best).x
}
fn either[al: Alloc]() -> Int {
    let s = arena[al]();
    let r = alloc_ref(s, Q { x: 9 });
    let o = Own { h: None<Ref[s] Q>(), a: s };
    let e: Ei[s] = Look(r);
    destroy o;
    match e { Look(q) => q.x, Keep(_) => 0 }
}
fn shared[al: Alloc]() -> Int {
    let s = arena[al]();
    let r = alloc_ref(s, Q { x: 9 });
    let o = Has { c: Cur { r: r }, a: s };
    let v = View { c: Cur { r: r } };
    let t = Both { all: None<Has[s]>(), best: v };
    destroy o;
    (*t.best.c.r).x
}
struct Tri<X, Y, Z>: forget { one: X, two: Y, all: Option<Z> }
fn views[al: Alloc]() -> Int {
    let e = arena[al]();
    let r0 = alloc_ref(e, Q { x: 1 });
    let s = arena[al]();
    let r = alloc_ref(s, Q { x: 9 });
    let o = Own { h: None<Ref[s] Q>(), a: s };
    let v0 = View { c: Cur { r: r0 } };
    let v = View { c: Cur { r: r } };
    let t = Tri<View[e], View[s], Own[s]> { one: v0, two: v, all: Some<Own[s]>(o) };
    t.all = None<Own[s]>();
    (*t.two.c.r).x
}
fn main[al: Alloc]() -> Int { phantom[al]() +% overwritten[al]() +% either[al]() +% shared[al]() +% views[al]() }
