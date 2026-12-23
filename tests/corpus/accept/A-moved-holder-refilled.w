// corpus.md §5.W.25 A-moved-holder-refilled ✅ W-Move: a value moved out of a variable is its new binding's, and a borrow of one bound again is a copy, whatever the variable takes afterwards: `let of = e; of = t` leaves `e` on what it borrowed; `let y = x; x = mk(…)` keeps both, straight, in a branch, in a `with`, in a loop, and for an enum refilled with another variant, each value read and released once
// Found by the port: native code bound the new name to the old one's slot where the type is a homed struct holding another, so the write reached both, `borrows` gave 22 and a block was freed twice.
//~ OUTCOME value 12
//~ TRACE straight, one, two, branch, three, four, with, five, six, loop, seven, eight, nine, enum, ten
struct S: destruct { a: Int, held: Box[home] Int }
struct T: destruct { s: S[home] }
enum E: destruct { Full(S[home]), Gone }
effect Tell { tail op say() -> Unit; }
handler Say for Tell { tail say() { () } }
fn mk[al: Alloc](n: Int) -> T { T { s: S { a: n, held: new[al] (n) } } }
fn both(t: &T[_]) -> Int { *t.s.held +% t.s.a }
fn borrows(e: &T[_], t: &T[_]) -> Int {
    let of = e;
    of = t;
    e.s.a *% 10 +% of.s.a
}
fn main[al: Alloc]() -> Int {
    let a = mk[al](1);
    let b = mk[al](2);
    let r = borrows(&a, &b);
    event("straight");
    let c = a;
    a = mk[al](3);
    if both(&c) == 2 { event("one") } else { () };
    if both(&a) == 6 { event("two") } else { () };
    destroy c;
    event("branch");
    let d = a;
    if r == 12 { a = mk[al](4) } else { a = mk[al](5) };
    if both(&d) == 6 { event("three") } else { () };
    if both(&a) == 8 { event("four") } else { () };
    destroy d;
    event("with");
    let e = a;
    with t = Say { t.say(); a = mk[al](6) };
    if both(&e) == 8 { event("five") } else { () };
    if both(&a) == 12 { event("six") } else { () };
    destroy e;
    event("loop");
    for i in 0..3 {
        let g = a;
        a = mk[al](i);
        if both(&g) == 12 { event("seven") } else { () };
        if i == 1 { if both(&g) == 0 { event("eight") } else { () } } else { () };
        if i == 2 { if both(&g) == 2 { event("nine") } else { () } } else { () };
        destroy g;
    };
    event("enum");
    let h = Full(S { a: 7, held: new[al] (8) });
    let k = h;
    h = Gone;
    let kv = match &k { Full(s) => *s.held +% s.a, Gone => 0 };
    if kv == 15 { event("ten") } else { () };
    destroy h;
    destroy k;
    destroy a;
    destroy b;
    r
}
