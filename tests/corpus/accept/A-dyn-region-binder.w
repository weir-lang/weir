// corpus.md §5.W.18 A-dyn-region-binder ✅ a `dyn` type binds regions, `Box[home] dyn for<r: region> fn(&Box[r] Pair) -> Int`: each call instantiates `r`, so one box field reads a box in one arena and then a box in another
// R-Dyn clause 6 (decision 9840): the literal `dyn[al] for<r: region> |p: &Box[r] Pair| …` is checked with `r` its own region, as a closure literal's binders are, and the box's type is equal to the field's up to its binders' names. A view names no region (decision 12554), so the binder is shown over a box.
//~ EVERY value 9
struct Pair: forget { a: Int, b: Int }
struct Cell: destruct { f: Box[home] dyn for<r: region> fn(&Box[r] Pair) -> Int }
fn main[al: Alloc]() -> Int {
    let c = Cell { f: dyn[al] for<r: region> |p: &Box[r] Pair| -> Int { p.a +% p.b } };
    let ar = arena[al]();
    let x = with ar {
        let b = new[ar.alloc] Pair { a: 4, b: 3 };
        let g = &c.f;
        let n = g(&b);
        forget b;
        n
    };
    destroy ar;
    let aq = arena[al]();
    let y = with aq {
        let b = new[aq.alloc] Pair { a: 1, b: 1 };
        let g = &c.f;
        let n = g(&b);
        forget b;
        n
    };
    destroy aq;
    destroy c;
    x +% y
}
