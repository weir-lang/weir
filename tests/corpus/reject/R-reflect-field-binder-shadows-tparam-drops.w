// corpus.md §5.W.17 R-reflect-field-binder-shadows-tparam-drops ❌ R-Reflect, W-Name: R-reflect-field-binder-shadows-tparam with `Format`'s `Self_` bounded `drops {}`, which reads the drop row of the binder `f` that shadows the handler's `f`
// Decision 5417 (W-FieldLoop clause 2): the binder's owner is read outside the binder, so its drop row is the handler parameter's and the check ends with the parent case's diagnostics (it overflowed its stack chasing `f` to itself; found by mutation, `WEIR_MUT_SEED=1` mutant 104505, `tparam-bound@drops`). Since decision 9730 the binder itself is W-Name (clause 5), and the check goes on past it.
//~ ERROR W-Name @18
//~ ERROR W-Name @23
//~ ERROR R-Reflect @37
//~ ERROR W-Name @37
//~ ERROR W-Name @40
//~ ERROR W-Name @42
effect Out {
    tail op put_str(s: Str) -> Unit;
    tail op put_int(n: Int) -> Unit;
}

effect Format<Self_: drops {}> {
    tail op fmt(__self: &Self_) -> Unit row {Out};
}

canon Format<Int> = FormatInt;

handler DeriveFormat<f: reflect struct(Format)>[o: Out] for Format<f> {
    tail fmt(__self: &f) {
        o.put_str(type_name<f>());
        comptime for f in fields<f>() {
            o.put_str(f.name);
            with h = canon Format<f>[o] { h.fmt(&__self.[f]) }
        }
    }
}

handler Print for Out {
    tail put_str(s: Str) { event(s) }
    tail put_int(n: Int) {
        if n == 1 { event("1") } else if n == 2 { event("2") } else { event("?") }
    }
}

canon Format<Point> = DeriveFormat<Point>;

fn main() -> Unit {
    let p = Point { x: 1, y: 2 };
    let mza2 = p;
    with o = Print { with h = canon Format<Point>[o] { h.fmt(&mza2) } }
}
