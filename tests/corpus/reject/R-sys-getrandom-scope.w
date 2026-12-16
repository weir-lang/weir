// corpus.md §5.R.6 R-sys-getrandom-scope ❌ R-Sys, R-Device, W-Type, W-Arity: `op_getrandom` is `sys_run`'s operand under the root's `Sys` only, so no entropy is ambient (R-NoAmbient): another effect's capability does not run it, it does not stand alone as a value, `sys_try` does not take it (it never would block), its one operand is a `&mut Slice u8` the device writes, not a shared borrow or an integer, and it takes exactly one; the unchecked run halts ill-formed at the shared borrow it would write through
//~ UNCHECKED ill-formed

//~ ERROR R-Sys @11
//~ ERROR R-Device @12
//~ ERROR W-Type @15
//~ ERROR W-Type @16
//~ ERROR W-Arity @17
//~ ERROR R-Sys @18
effect Other { tail op o() -> Int; }
fn g[o: Other](b: &mut Slice u8) -> Unit { sys_run[o](op_getrandom(b)) }
fn h(b: &mut Slice u8) -> Unit { op_getrandom(b) }
fn main[sy: Sys]() -> Int {
    let b: Array[8] u8 = array_repeat(0u8, 8);
    sys_run[sy](op_getrandom(&b));
    sys_run[sy](op_getrandom(5));
    sys_run[sy](op_getrandom());
    match sys_try[sy](op_getrandom(array_view_mut(&mut b))) { Some(u) => 0, None => 1 }
}
