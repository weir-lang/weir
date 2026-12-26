// Replaces tests/native.rs `generic_handlers_throw_and_arena_boxes_differential`.
struct N: forget { x: Int }
struct G: destruct { tag: Str } drop { event(self.tag) }
handler CatchInt for Throw<Int> { raise throw(e: Int) { event("caught"); e +% 100 } }
fn may_fail[t: Throw<Int>](x: Int) -> Result<Int, Str> {
    if x < 0 { t.throw(0 -% x) } else if x == 0 { Err<Int, Str>("zero") } else { Ok<Int, Str>(x) }
}
fn main[alloc: Alloc]() -> Int {
    let a = arena[alloc]();
    let ob = with a {
        if coin() { Some<Box[a] N>(new[a.alloc] N { x: 7 }) } else { None<Box[a] N> }
    };
    let base = match ob {
        Some(b) => { let v = b.x; destroy b; v },
        None => 3,
    };
    let og = if coin() { Some<G>(G { tag: "drop_g" }) } else { None<G> };
    destroy og;
    let res = with t = CatchInt {
        let r = may_fail[t](if coin() { 0 -% 5 } else { base });
        match r {
            Ok(n) => n,
            Err(_) => 0,
        }
    };
    res
}

//> outcome: value 3
//> trace:
