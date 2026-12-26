// Building reflected values natively (systems.md §12.13.2, decision 823): the B1 corpus cases
// (derived `Decode` of an enum with and without its abort's destroyed prefix, the exit prefix of a
// derived `Parse`, `Clone` through `comptime match`, an empty enum, linear fields, a struct
// literal, a built-in's `Option`), and a struct literal whose third field leaves it by a `break`
// and by a `return` across a `with` body, each destroying the two fields evaluated, match the
// interpreter at both opt levels.
// Replaces tests/native.rs `reflected_literal_differential`.
effect Out { tail op put(s: Str) -> Unit; }
handler Print for Out { tail put(s: Str) { event(s) } }
struct Res: destruct { n: Int } drop { event("drop") }
struct P: destruct { a: Res, b: Res, c: Int }
effect Mk<Self_> { tail op mk(n: Int) -> Self_; }
handler MkRes for Mk<Res> { tail mk(n: Int) { Res { n: n } } }
canon Mk<Res> = MkRes;
handler MkInt for Mk<Int> { tail mk(n: Int) { n } }
canon Mk<Int> = MkInt;
fn by_break<T: reflect struct(Mk)>(n: Int) -> Option<T> {
    loop {
        break Some<T>(T {
            [f]: {
                if f.index == 2usize { if n == 0 { break None<T> } else { () } } else { () };
                with h = canon Mk<f> { h.mk(n) }
            }
        })
    }
}
fn by_return<T: reflect struct(Mk)>(n: Int) -> Option<T> {
    Some<T>(T {
        [f]: with o = Print {
            if f.index == 2usize { if n == 0 { o.put("ret"); return None<T> } else { () } } else { () };
            with h = canon Mk<f> { h.mk(n) }
        }
    })
}
fn take(x: Option<P>) -> Int {
    match x { Some(p) => { let k = p.c; destroy p; k }, None => 100 }
}
fn main() -> Int {
    let a = take(by_break<P>(3));
    let b = take(by_break<P>(0));
    let c = take(by_return<P>(4));
    let d = take(by_return<P>(0));
    a +% b +% c +% d
}

//> outcome: value 207
//> trace: drop, drop, drop, drop, drop, drop, ret, drop, drop
