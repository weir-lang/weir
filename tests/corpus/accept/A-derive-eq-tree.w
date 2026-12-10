// corpus.md §5.W.17 A-derive-eq-tree ✅ R-Canon, R-Reflect, W-FieldLoop: a derived `Eq` compares two trees through `Eq<Box[_] T>`, installed per use

// `DeriveEq` walks the variants of `T` and, in the variant both sides hold, each payload field, comparing it through `canon Eq<f>`. `Tree`'s fields are `Int` and `Box[home] Tree`: the box's canonical handler `EqBox<Tree>` takes `e: Eq<Tree>`, which its installation supplies by installing `canon Eq<Tree>` again, one installation per use, so the recursion needs no capability supplied where `DeriveEq<Tree>` is installed (systems.md §12.5). Both trees are `Node(Leaf(1), Leaf(2))`: value true.
// --- shared setup ---
effect Eq<Self_> { tail op eq(__self: &Self_, o: &Self_) -> Bool; }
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
// --- case ---
//~ OUTCOME value true
fn main[al: Alloc, fr: Free]() -> Bool {
    let t = new[al] Node(new[al] Leaf(1), new[al] Leaf(2));
    let u = new[al] Node(new[al] Leaf(1), new[al] Leaf(2));
    let same = with h = canon Eq<Tree> { h.eq(&*t, &*u) };
    destroy t;
    destroy u;
    same
}
//| trait Eq { fn eq(&self, o: &Self) -> Bool; }
//| impl DeriveEq<T: reflect(Eq)> Eq for T {
//|     fn eq(&self, o: &T) -> Bool {
//|         comptime for v in variants::<T>() {
//|             match self {
//|                 [v](a) => match o {
//|                     [v](b) => { comptime for f in v.fields() { if !a.[f].eq(&b.[f]) { return false } }; return true },
//|                     _ => return false,
//|                 },
//|                 _ => (),
//|             }
//|         }
//|         false
//|     }
//| }
//| enum Tree { Leaf(Int), Node(Box<Tree> in home, Box<Tree> in home) }
//| impl Eq for Tree = DeriveEq;
//| fn main() -> Bool with Alloc {
//|     let t = new Node(new Leaf(1), new Leaf(2));
//|     let u = new Node(new Leaf(1), new Leaf(2));
//|     (*t).eq(&*u)
//| }
