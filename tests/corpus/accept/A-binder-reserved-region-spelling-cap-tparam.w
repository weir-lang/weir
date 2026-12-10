// corpus.md §5.V A-binder-reserved-region-spelling-cap-tparam ✅ W-Name A capability spelled `heap` and a type parameter spelled `home`: neither is a value or region binder, and no written region reads them, so decision 3790's ban leaves both; `_` binds nothing and stays a wildcard
//~ OUTCOME value 7
struct P: forget { x: Int }
fn same<home: copy>(x: home) -> home { x }
fn make[heap: Alloc](v: Int) -> Int {
    let a = arena[heap]();
    let q = alloc_ref(a, P { x: v });
    q.x
}
fn main[heap: Alloc]() -> Int {
    let _ = 1;
    same<Int>(make[heap](7))
}
