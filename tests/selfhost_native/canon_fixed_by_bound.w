// A `canon` whose first argument leaves a parameter open takes it from its bounds (R-Canon clause
// 5), and an `&mut` is not an `&` to it.
effect Next<Self_, Item: forget> { tail op next(__self: &mut Self_) -> Item; }
effect Say<Self_> { tail op say(__self: &Self_) -> Int; }
struct Up: forget { n: Int }
struct Twice<I>: forget { i: I }
handler NextUp for Next<Up, Int> { tail next(__self: &mut Up) { __self.n = __self.n +% 1; __self.n } }
canon Next<Up, Int> = NextUp;
struct Pair<A, B>: forget { a: A, b: B }
handler NextTwice<I: owned canon(Next<A>), A: forget copy owned>[n: Next<I, A>] for Next<Twice<I>, Pair<A, A>> {
    tail next(__self: &mut Twice<I>) {
        let a = n.next(&mut __self.i);
        let b = n.next(&mut __self.i);
        Pair<A, A> { a: a, b: b }
    }
}
canon<I: owned canon(Next<A>), A: forget copy owned> Next<Twice<I>, Pair<A, A>> = NextTwice<I, A>;
handler SayRef<T> for Say<&T> { tail say(__self: &&T) { 1 } }
handler SayMut<T> for Say<&mut T> { tail say(__self: &&mut T) { 2 } }
canon<T> Say<&T> = SayRef<T>;
canon<T> Say<&mut T> = SayMut<T>;
fn main() -> Int {
    let t = Twice<Up> { i: Up { n: 0 } };
    let p = with h = canon Next<Twice<Up>, Pair<Int, Int>> { h.next(&mut t) };
    let x = 0;
    let s = &x;
    let one = with h = canon Say<&Int> { h.say(&s) };
    let m = &mut x;
    let two = with h = canon Say<&mut Int> { h.say(&m) };
    p.a *% 1000 +% p.b *% 100 +% one *% 10 +% two
}
