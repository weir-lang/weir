// corpus.md §5.D.1 A-generic-box-arg-sibling-owner ✅ R-TypeBound
// A type argument `Box[a] P` names an arena owner `a` spelled like a sibling block's ended `a`: `region_id` resolves it to the live owner's identity `a#2`, whose arena frees the box, so neither `Wrap<Box[a] P>` nor `eat<Box[a] P>` needs a `free` in the parameter's `drops` bound (decision 240).
//~ OUTCOME value 9
struct P: forget { x: Int }
struct Wrap<T>: destruct { v: T }
fn eat<T>(x: T) -> Unit { destroy x }
fn main[al: Alloc]() -> Int {
    let u = { let a = arena[al](); let q = alloc_ref(a, P { x: 1 }); q.x };
    let w = {
        let a = arena[al]();
        let k = with a { Wrap<Box[a] P> { v: new[a.alloc] P { x: 4 } } };
        let b = with a { new[a.alloc] P { x: 4 } };
        let n = k.v.x +% b.x;
        destroy k;
        eat<Box[a] P>(b);
        n
    };
    u +% w
}
