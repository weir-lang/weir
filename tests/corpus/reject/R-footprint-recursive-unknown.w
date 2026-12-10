// corpus.md §5.K.30 R-footprint-recursive-unknown ❌ W-Type, W-Name: a recursive call handing `&mut q.v` over an unknown type
// Each round grew the footprint by one field (`v`, `v.v`, …), so rounds never ended; paths are now cut to their covering prefix (mutation fuzzer, decision 436).
//~ ERROR W-Name @9
//~ ERROR W-Name @11
//~ ERROR W-Name @13
//~ ERROR W-Type @15
//~ ERROR W-Type @19
//~ ERROR W-Name @23
fn bump(q: &mut V) -> Unit {
    {
        let e = V { v: 7 };
        let f = || -> Unit {
            z = e;
        };
        bump(&mut q.v);
        f();
        ()
    };
    q.v = 9
}

fn main() -> Int {
    let z = V { v: 0 };
    z.v
}
