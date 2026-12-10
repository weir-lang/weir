// corpus.md §5.K.59 A-owner-guard-run-restores-active ✅ R-Owner: an owner activation inside the guarded expression stays active after an abort point that ran the guard
// The guard runs at `g[t](n)` in its own scope, outside `with s`; `new[s.alloc]` after it is still inside the activation (R-Owner). Value 2. (kills `delete ctx.active.extend(active); [stmt.delete_call]`)
//~ OUTCOME value 2
struct P: forget { x: Int }
fn g[t: Throw](n: Int) -> Int { if n < 0 { t.throw("neg") } else { n } }
fn f[al: Alloc, t: Throw](n: Int) -> Int {
    let s = arena[al]();
    { with s { g[t](n); let b = new[s.alloc] P { x: n }; let v = b.x; destroy b; v } } on_abort { () }
}
fn main[al: Alloc, t: Throw]() -> Int { f[al, t](2) }
