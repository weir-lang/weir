// corpus.md §5.W.17 A-derive-eq-box-per-use ✅ R-Canon, W-FieldLoop: recursion through `Box` installs `canon Eq<Tree>` once per use

// Each `Box[home] Tree` field is compared by `EqBox<Tree>`, whose `e: Eq<Tree>` is a nested canonical installation made when `EqBox<Tree>` is installed for that field (R-Canon clause 5): the recursion goes one level per installation, as deep as the trees. `Node(Leaf(1), Node(Leaf(2), Leaf(3)))` against `Node(Leaf(1), Node(Leaf(2), Leaf(4)))`: the trace shows each box and `Int` comparison, stopping at the first unequal `Int`. Value false.
// --- shared setup ---
effect Eq<Self_> { tail op eq(__self: &Self_, o: &Self_) -> Bool; }
handler EqInt for Eq<Int> { tail eq(__self: &Int, o: &Int) { event("int"); *__self == *o } }
canon Eq<Int> = EqInt;
handler EqBox<T>[e: Eq<T>] for Eq<Box[_] T> {
    tail eq(__self: &Box[_] T, o: &Box[_] T) { event("box"); e.eq(&**__self, &**o) }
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
// --- case ---
//~ OUTCOME value false
//~ TRACE box, int, box, box, int, box, int
fn main[al: Alloc, fr: Free]() -> Bool {
    let t = new[al] Node(new[al] Leaf(1), new[al] Node(new[al] Leaf(2), new[al] Leaf(3)));
    let u = new[al] Node(new[al] Leaf(1), new[al] Node(new[al] Leaf(2), new[al] Leaf(4)));
    let same = with h = canon Eq<Tree> { h.eq(&*t, &*u) };
    destroy t;
    destroy u;
    same
}
