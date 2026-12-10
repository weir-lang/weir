// corpus.md §5.W.17 R-reflect-field-binder-shadows-tparam ❌ R-Reflect, W-Name
// A `comptime for` binder named like the handler's type parameter (`for f in fields<f>()`): a field binder whose reflected type names it again expanded forever when a perform counted its storage (decision 666; timeout, found by mutation: `WEIR_MUT_SEED=6640` mutant 752609, `targ-swap > alias-let > binder-rename@type-param` on A-derive-format-names). Each binder now expands once. Since decision 9730 the binder itself is W-Name (clause 5).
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

effect Format<Self_> {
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
