// A reflected literal left midway destroys the fields it has, the last first (W-FieldLoop clause
// 5): `copy` fails on the third field of a struct and of a variant's payload.
effect Dup<Self_> { fallible op dup(__self: &Self_) -> Self_ row { Throw }; }
struct Loud: destruct { n: Int } drop { event(if self.n == 1 { "drop 1" } else { "drop 2" }) }
handler DupLoud[t: Throw] for Dup<Loud> {
    fallible dup(__self: &Loud) { if __self.n == 3 { t.throw("third") } else { Loud { n: __self.n } } }
}
canon Dup<Loud> = DupLoud;
handler DeriveDup<T: reflect(Dup)>[t: Throw] for Dup<T> {
    fallible dup(__self: &T) {
        comptime match &*__self {
            [v](a) => [v] { [f]: with h = canon Dup<f>[t] { h.dup(&a.[f]) } },
        }
    }
}
struct Three: destruct { a: Loud, b: Loud, c: Loud }
enum Some3: destruct { No, Yes(Loud, Loud, Loud) }
canon Dup<Three> = DeriveDup<Three>;
canon Dup<Some3> = DeriveDup<Some3>;
handler Caught for Throw { raise throw(e: Str) { event(e) } }
fn main() -> Int {
    let s = Three { a: Loud { n: 1 }, b: Loud { n: 2 }, c: Loud { n: 2 } };
    let whole = with t = Caught { let c = with h = canon Dup<Three>[t] { h.dup(&s) }; destroy c };
    s.c.n = 3;
    with t = Caught { let c = with h = canon Dup<Three>[t] { h.dup(&s) }; destroy c };
    destroy s;
    let e = Yes(Loud { n: 1 }, Loud { n: 2 }, Loud { n: 3 });
    with t = Caught { let c = with h = canon Dup<Some3>[t] { h.dup(&e) }; destroy c };
    destroy e;
    0
}
