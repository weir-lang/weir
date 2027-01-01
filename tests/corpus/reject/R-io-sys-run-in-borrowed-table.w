// corpus.md §5.R.6 R-io-sys-run-in-borrowed-table ❌ R-Sys: R-io-sys-run-in-in-function inside a clause: the table is a borrow of `self.s` bound to a local, not the place `self.s`, so a cancel request could not be traced to the call through it. Static only
// Decision 2600 (kills `check_sys`'s `self_field(t).is_some() && ctx.resume_site && ctx.clause.is_some()` with either `&&` replaced by `||`, decision 2560): in a clause the last two hold, so either mutant took the local `t` as the table and reported W-Type for its type, `&Slots[Unit, once]`, where R-Sys refuses it. The unchecked run never performs `accept`.
//~ ERROR R-Sys @8
effect Net { tail op accept(l: &Fd) -> Int; }
handler Blocking[sy: Sys](s: Slots[Unit, once]) for Net shared cross {
    tail accept(l: &Fd) {
        let t = &self.s;
        match sys_run_in[sy](t, op_accept(l, 9223372036854775807)) {
            Some(r) => match r { Ok(c) => { sys_run[sy](op_close(c)); 1 }, Err(e) => 0 },
            None => 0
        }
    }
    finally { slot_drop(self.s) }
}
fn main[sy: Sys, al: Alloc]() -> Int { with ex = Blocking[sy](slots[al]()) { 0 } }
