// corpus.md §5.K.43 R-type-walk-homed-droprow ❌ R-DropRow: one destroy reaches `A` homed in `heap` and in `r`, whose box field holds `B[home]`: the drop row walks `B[heap]` and `B[r]`, and `B[r]`'s glue needs `Alloc[r]`
// (found by mutation, decision 7289) `drop_row_in` substitutes a homed instance's home into its field types before it walks them (`at_home`), so each instance entered names its own home and the walk, which enters each (query, instance) once, meets `B[r]` as another instance than `B[heap]`. Unsubstituted, both fields are `B[home]`, entered once under `A[heap]`, and the row lacks `B`'s glue in `r`. Checked without, the glue runs in `r` with no `Alloc` supplied.
//~ ERROR R-DropRow @8
//~ UNCHECKED violation ambient
struct B: destruct { c: Box[home] Int } drop[al: Alloc[home]] { () }
struct A: destruct { b: Box[home] B[home] }
struct Two<T, U>: destruct { x: T, y: U }
fn k<r: region>[al: Alloc[heap], fr: Free[r]](t: Two<A[heap], A[r]>) -> Int { destroy t; 0 }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    with a {
        let y: A[a] = A { b: new[a.alloc] B { c: new[a.alloc] (2) } };
        let x: A[heap] = A { b: new[al] B { c: new[al] (1) } };
        k[al, a.free](Two<A[heap], A[a]> { x: x, y: y })
    }
}
