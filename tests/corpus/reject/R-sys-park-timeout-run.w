// corpus.md §5.R.6 R-sys-park-timeout-run ❌ R-Sys: `op_park_timeout` is `slot_submit`'s operand alone (R-Device clause 9): `sys_run`, `sys_run_in` and `sys_try` hold no key a `slot_wake` could reach, so a park they ran could only time out; the unchecked run refuses them
//~ UNCHECKED ill-formed

effect Nap {
    tail op nap(d: Int) -> Option<Bool>;
}
handler Sleeper[sy: Sys](s: Slots[Unit, once]) for Nap shared cross {
    tail nap(d: Int) { sys_run_in[sy](self.s, op_park_timeout(d)) }
    finally { slot_drop(self.s) }
}
//~ ERROR R-Sys @8
//~ ERROR R-Sys @15
//~ ERROR R-Sys @16
fn main[sy: Sys, al: Alloc]() -> Int {
    let ran = sys_run[sy](op_park_timeout(5));
    let tried = match sys_try[sy](op_park_timeout(5)) { Some(b) => 1, None => 0 };
    with p = Sleeper[sy](slots[al]()) {
        match p.nap(5) { Some(b) => tried, None => 0 }
    }
}
