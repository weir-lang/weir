// corpus.md §5.L.4 R-store-clause-behind-type-param ❌ R-Loan: a generic `via<T>` performs on its capability with its `&T`, whose clause, for `T = Mutex[Option<&Int>]`, stores the borrow its handler holds there; `n`, lent to the handler, is written while the mutex holds it
// What a clause stores was landed by the types of the code that performs, which a type parameter or a field hides from every call around it (R-Store clause 17, decision 16570).
//~ ERROR R-Loan @19
//~ UNCHECKED violation frozen-referent
effect G<T> { tail op put(x: &T) -> Unit; }
effect GV<T> { tail op pv(x: T) -> Unit; }
effect GB<T> { tail op pb(x: &Bx<T>) -> Unit; }
effect Go { tail op go() -> Unit; }
struct Bx<T>: forget { m: &T }
handler H2[Lock: Lock](b: &Int) for G<Mutex[Option<&Int>]> { tail put(x: &Mutex[Option<&Int>]) { let k = self.b; Lock.with_lock(&*x, |o: &mut Option<&Int>| -> Unit { *o = Some<&Int>(k); }) } }
handler HV[Lock: Lock](b: &Int) for GV<&Mutex[Option<&Int>]> { tail pv(x: &Mutex[Option<&Int>]) { let k = self.b; Lock.with_lock(&*x, |o: &mut Option<&Int>| -> Unit { *o = Some<&Int>(k); }) } }
handler HB[Lock: Lock](b: &Int) for GB<Mutex[Option<&Int>]> { tail pb(x: &Bx<Mutex[Option<&Int>]>) { let k = self.b; Lock.with_lock(&*x.m, |o: &mut Option<&Int>| -> Unit { *o = Some<&Int>(k); }) } }
fn rd[l: Lock](m: &Mutex[Option<&Int>]) -> Int { l.with_lock(&*m, |o: &mut Option<&Int>| -> Int { match *o { Some(r) => *r, None => 0 } }) }
fn via<T>[g: G<T>](x: &T) -> Unit { g.put(x) }
fn m0[l: Lock]() -> Int {
    let n = 5;
    let m: Mutex[Option<&Int>] = mutex<Option<&Int>>(None<&Int>());
    with h = H2[l](&n) { via<Mutex[Option<&Int>]>[h](&m) }; n = 7;
    rd[l](&m) }
fn main[l: Lock]() -> Int { m0[l]() }
