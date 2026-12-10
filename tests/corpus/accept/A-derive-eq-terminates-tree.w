// corpus.md §5.W.17 A-derive-eq-terminates-tree ✅ R-Canon: a derived `Eq` of a `terminates` trait compares two `Box`-recursive trees under `realtime` (decision 3815)
// A-derive-eq-tree with `eq` declared `terminates`. `DeriveEq<Tree>` installs `canon Eq<Box[home] Tree>`, whose `EqBox<Tree>` installs `Eq<Tree>` again through its trait capability: the type grows on the first edge and shrinks on the second, so the cycle is not structural, but every edge hands `eq` a strict part of the value its own `&Self` argument borrows (`&a.[f]`, a payload field; `&**__self`, a box's contents), so it descends the frozen trees and ends (R-Canon clause 9). Value true.
//~ OUTCOME value true
effect Eq<Self_> { tail op eq(__self: &Self_, o: &Self_) -> Bool terminates; }
handler EqInt for Eq<Int> { tail eq(__self: &Int, o: &Int) { *__self == *o } }
canon Eq<Int> = EqInt;
handler EqBox<T>[e: Eq<T>] for Eq<Box[_] T> {
    tail eq(__self: &Box[_] T, o: &Box[_] T) { e.eq(&**__self, &**o) }
}
canon<T: canon(Eq)> Eq<Box[_] T> = EqBox<T>;
handler DeriveEq<T: reflect(Eq)> for Eq<T> {
    tail eq(__self: &T, o: &T) {
        comptime for v in variants<T>() {
            match &*__self {
                [v](a) => match &*o {
                    [v](b) => {
                        comptime for f in v.fields() {
                            let same = with h = canon Eq<f> { h.eq(&a.[f], &b.[f]) };
                            if same { () } else { return false }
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
enum Tree: destruct { Leaf(Int), Node(Box[home] Tree, Box[home] Tree) }
canon Eq<Tree> = DeriveEq<Tree>;
fn same<T>[Eq: Eq<T>](x: &T, y: &T) -> Bool within realtime { Eq.eq(x, y) }
fn main[al: Alloc, fr: Free]() -> Bool {
    let t = new[al] Node(new[al] Leaf(1), new[al] Leaf(2));
    let u = new[al] Node(new[al] Leaf(1), new[al] Leaf(2));
    let r = with h = canon Eq<Tree> { same<Tree>[h](&*t, &*u) };
    destroy t;
    destroy u;
    r
}
//| trait Eq { fn eq(&self, o: &Self) -> Bool terminates; }
//| impl<T: Eq> Eq for Box<T> {
//|     fn eq(&self, o: &Box<T>) -> Bool { (**self).eq(&**o) }
//| }
//| enum Tree { Leaf(Int), Node(Box<Tree> in home, Box<Tree> in home) }
//| impl Eq for Tree = DeriveEq;
