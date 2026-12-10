// corpus.md §5.V R-generic-placed-variant ❌ W-Type, W-Arity, R-Home
// `alloc_ref(a, V<T>(…))` places a generic variant literal in `a` (`check_expr_in`): a bare generic nullary variant `HNone<Int>` is placed in `a`, while a bare non-nullary variant `Some<Int>` is W-Arity, a call with arguments `HSome<Int>(r2, 1)` reports R-Home when the payload's home mismatches `a`, a non-nullary variant called with `()` (`Some<Int>()`) is W-Arity, and a non-variant call in `alloc_ref` is not treated as a bare variant.
//~ ERROR W-Arity @17
//~ ERROR R-Home @18
//~ ERROR W-Type @19
//~ ERROR W-Arity @20
//~ ERROR W-Arity @21
struct P: forget { x: Int }
enum HoldOpt<T>: forget { HSome(Ref[home] P, T), HNone }
enum PlainOpt: forget { PSome(Int), PNone }
fn mk_ref() -> Int { 1 }
fn main[alloc: Alloc]() -> Unit {
    let a1 = arena[alloc]();
    let a2 = arena[alloc]();
    let r2 = alloc_ref(a2, P { x: 2 });
    let ok: Ref[a1] HoldOpt<Int>[a1] = alloc_ref(a1, HNone<Int>);
    let bad_arity = alloc_ref(a1, Some<Int>);
    let bad_home = alloc_ref(a1, HSome<Int>(r2, 1));
    let bad_ty: Ref[a1] Str = alloc_ref(a1, mk_ref());
    let bad_empty_call = Some<Int>();
    let bad_plain = alloc_ref(a1, PSome());
    ()
}
