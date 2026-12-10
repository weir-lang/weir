// corpus.md §5.V R-generic-structural-kinds ❌ R-Linear, R-NoMove, R-ContCapture, R-Migrate, R-DropRow, W-ExplicitDrop, W-Move
// Structural kind queries on generic structs, enums and abstract `T` (`Index::discard_abandons`, `owns_cont_in`, `is_copy_in`, `is_fix_in`, `portable_in`): `discard` of a linear struct holding `T: forget` (not `copy`) is R-Linear because `T` may own a `Box` (explicit-drop monitor); a clause returning a `Box` holding a continuation or a wrapper holding `T` with `Owner::Own` is R-ContCapture; a struct/enum holding `T: fix` is `fix` (R-NoMove); a struct/enum holding non-portable `T` is non-portable across a `strict` migration point (R-Migrate); `destroy[caps]` on a boxed struct checks its fields' glue lexically (`nested_glue_in`).
//~ ERROR R-Linear @28
//~ ERROR R-ContCapture @31
//~ ERROR W-ExplicitDrop @36
//~ ERROR R-ContCapture @37
//~ ERROR W-Move @38
//~ ERROR R-NoMove @44
//~ ERROR R-NoMove @45
//~ ERROR R-NoMove @48
//~ ERROR R-NoMove @49
//~ ERROR R-Migrate @52
//~ ERROR R-DropRow @56
//~ UNCHECKED violation explicit-drop
effect Lg { tail op log(m: Str) -> Unit; }
effect Fs { tail op close(n: Int) -> Unit; }
struct G: destruct { n: Int } drop { event("drop") }
struct P: forget { n: Int }
struct Pin: forget fix { n: Int }
struct InnerFs: destruct { n: Int } drop[f: Fs] { f.close(self.n) }
struct OuterLg<T>: destruct { v: T } drop[l: Lg] { l.log("lg") }
struct LinHold<T: forget>: linear { v: T }
struct MovWrap<T: fix>: forget { v: T }
enum MovEnum<T: fix>: forget { V(T), E }
struct BoxHold<T: linear>: linear { v: T }
effect Park<T: linear> { once op park() -> Unit; }
fn bad_discard<T: forget>(x: LinHold<T>) -> Unit {
    discard x
}
handler BadClause[a: Alloc {alloc: tail}] for Park<Cont[Unit, once]> {
    once park() cont k {
        let b = new[a] BoxHold<Cont[Unit, once]> { v: k };
        b
    }
}
handler BadClauseT<T: destruct>(v: T) for Park<Cont[Unit, once]> {
    once park() cont k {
        let b = BoxHold<T> { v: self.v };
        cancel k;
        b
    }
}
fn bad_fix_struct<T: forget fix>(x: MovWrap<T>) -> MovWrap<T> {
    let y = x;
    y
}
fn bad_fix_enum<T: forget fix>(x: MovEnum<T>) -> MovEnum<T> {
    let y = x;
    y
}
fn bad_portable<T: forget copy>(x: T) -> T {
    with io = WorkStealing { io.readable(); x }
}
fn bad_boxed_nested_glue[a: Alloc {alloc: tail}, f: Free {free: tail}, l: Lg {log: tail}]() -> Unit {
    let b = new[a] OuterLg<InnerFs> { v: InnerFs { n: 1 } };
    destroy[l] b
}
fn main[alloc: Alloc]() -> Unit {
    let a = arena[alloc]();
    let b = with a { new[a.alloc] P { n: 1 } };
    bad_discard<Box[a] P>(LinHold<Box[a] P> { v: b })
}
