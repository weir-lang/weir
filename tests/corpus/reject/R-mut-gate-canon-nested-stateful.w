// corpus.md §5.K.196 R-mut-gate-canon-nested-stateful ❌ R-Loan, R-Store: R-clone-elements-loop in Core W: a canonical `DupTwo<T>`'s clause holds two results of its nested `Dup`, whose row has `Alloc`, while a third is handed on beside them: a stateful trait's nested results may borrow what its handlers hold, the clause's `*self` among it (R-Canon clause 10 covers stateless traits only)
// (kills `src/check/reflect.rs:328:9: replace Index<'p>::stateless -> bool with true`, as of c44e5395, under which every trait was stateless, the nested results depended on nothing and the program was accepted)
//~ ERROR R-Loan @16
//~ ERROR R-Store @16
effect Dup<Self_> { tail op dup(__self: &Self_) -> Self_ row { Alloc }; }
handler DupInt for Dup<Int> { tail dup(__self: &Int) { *__self } }
canon Dup<Int> = DupInt;
struct Two<T>: forget { a: T, b: T }
fn keep<T: forget>(o: &mut Two<T>, v: T) -> Unit { destroy v }
handler DupTwo<T: forget>[d: Dup<T> row {Alloc}, al: Alloc] for Dup<Two<T>> {
    tail dup(__self: &Two<T>) {
        let x = d.dup(&__self.a);
        let y = d.dup(&__self.b);
        let out = Two<T> { a: x, b: y };
        let z = d.dup(&__self.a);
        keep<T>(&mut out, z);
        out
    }
}
canon<T: forget canon(Dup)> Dup<Two<T>> = DupTwo<T>;
fn main[al: Alloc]() -> Int {
    let t = Two<Int> { a: 1, b: 2 };
    let u = with h = canon Dup<Two<Int>>[al] { h.dup(&t) };
    u.a +% u.b
}
