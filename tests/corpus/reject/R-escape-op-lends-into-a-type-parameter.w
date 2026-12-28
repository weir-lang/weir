// corpus.md §5.K.67 R-escape-op-lends-into-a-type-parameter ❌ R-Escape: a generic function stores its own `&Int` where an op lends a part of a `T`, and gives the `T` back: its summary says the result may borrow that argument, which no value handed as a `T` brought (decision 16978)
//~ ERROR R-Escape @11
//~ UNCHECKED violation borrow-liveness
effect Mk<Self_> { tail op lm(s: &mut Self_) -> &mut Option<&Int> row {}; }
handler MO for Mk<Option<&Int>> { tail lm(s: &mut Option<&Int>) { s } }
canon Mk<Option<&Int>> = MO;
fn gv<T>[k: Mk<T>](t: T, v: &Int) -> T { let q = k.lm(&mut t); *q = Some<&Int>(v); t }
fn main() -> Int {
    with k = canon Mk<Option<&Int>> {
        let m = None<&Int>();
        { let x = 5; m = gv<Option<&Int>>[k](m, &x) };
        let y = 9;
        match m { Some(r) => *r, None => 1 }
    }
}
