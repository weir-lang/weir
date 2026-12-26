// Field and variant loops natively (systems.md §12.8):
// Replaces tests/native.rs `field_loop_differential`.
effect Eq<Self_> { tail op eq(__self: &Self_, o: &Self_) -> Bool; }
handler EqInt for Eq<Int> { tail eq(__self: &Int, o: &Int) { *__self == *o } }
canon Eq<Int> = EqInt;
handler EqBool for Eq<Bool> { tail eq(__self: &Bool, o: &Bool) { if *__self { *o } else { if *o { false } else { true } } } }
canon Eq<Bool> = EqBool;
handler EqBox<T>[e: Eq<T>] for Eq<Box[_] T> {
    tail eq(__self: &Box[_] T, o: &Box[_] T) { e.eq(&**__self, &**o) }
}
canon<T: canon(Eq)> Eq<Box[_] T> = EqBox<T>;
effect Out { tail op put(s: Str) -> Unit; }
handler Print for Out { tail put(s: Str) { event(s) } }
handler DeriveEq<T: reflect(Eq)> for Eq<T> {
    tail eq(__self: &T, o: &T) {
        comptime for v in variants<T>() {
            match &*__self {
                [v](a) => match &*o {
                    [v](b) => {
                        comptime for f in v.fields() {
                            let same = with h = canon Eq<f> { h.eq(&a.[f], &b.[f]) };
                            if same { () } else {
                                with p = Print { p.put(v.name); p.put(f.name); return false }
                            }
                        };
                        return true
                    },
                    _ => return false,
                },
                _ => (),
            }
        };
        false
    }
}
enum Tree: destruct { Leaf(Int), Node(Box[home] Tree, Box[home] Tree), Pair(Bool, Int) }
canon Eq<Tree> = DeriveEq<Tree>;
struct Six: forget copy { a: Int, b: Int, c: Bool, d: Int, e: Bool, f: Int }
canon Eq<Six> = DeriveEq<Six>;
fn b2s(b: Bool) -> Str { if b { "t" } else { "f" } }
fn main[al: Alloc, fr: Free]() -> Bool {
    let t = new[al] Node(new[al] Leaf(1), new[al] Pair(true, 3));
    let u = new[al] Node(new[al] Leaf(1), new[al] Pair(true, 4));
    let w = new[al] Node(new[al] Leaf(1), new[al] Pair(true, 3));
    let x = new[al] Leaf(1);
    let s1 = Six { a: 1, b: 2, c: true, d: 4, e: false, f: 6 };
    let s2 = Six { a: 1, b: 2, c: true, d: 4, e: true, f: 6 };
    let r1 = with h = canon Eq<Tree> { h.eq(&*t, &*u) };
    let r2 = with h = canon Eq<Tree> { h.eq(&*t, &*w) };
    let r3 = with h = canon Eq<Tree> { h.eq(&*t, &*x) };
    let r4 = with h = canon Eq<Six> { h.eq(&s1, &s2) };
    let r5 = with h = canon Eq<Six> { h.eq(&s1, &s1) };
    event(b2s(r1)); event(b2s(r2)); event(b2s(r3)); event(b2s(r4)); event(b2s(r5));
    destroy t;
    destroy u;
    destroy w;
    destroy x;
    r2
}

//> outcome: value true
//> trace: Pair, 1, Node, 1, Six, e, f, t, f, f, t
