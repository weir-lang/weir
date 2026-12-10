// corpus.md §5.K.56 R-ambient-destroy-through-mutex-pool ❌ R-Residual, R-BoundSupply: `realtime` code destroys a `Mutex` and a pool owner holding a struct whose glue calls an extern (decision 680)
// The glue a destroy runs is that of every struct its type holds by value, through a `Box`, an `Rc` or a `Mutex`, and in a tracked or pool owner's release list (`Index::glue_of`, R-NoAmbient clause 2): `destroy m` runs `Noisy`'s glue on the mutex's value, `destroy p` on the pool's live node, so each puts `foreign` in its line's row. Destroying the pool releases it through its backing, the root `Alloc` whose `Free` `realtime`'s open names admit, so the pool carries it into `rt_p` (R-BoundSupply clause 2), and its row `{heap, block, halt}` leaves `realtime` at the call. Unchecked, `effect-row` fires where `rt_m`'s destroy runs the glue's extern call (`foreign`). (kills `delete match arm Ty::Boxed(_, t) | Ty::Rc(_, t) | Ty::Mutex(t) in Index<'p>::glue_of`, `delete match arm Ty::Owner(RegionClass::Tracked | RegionClass::Pool, _, ts) in Index<'p>::glue_of`)
//~ ERROR R-Residual @10
//~ ERROR R-Residual @14
//~ ERROR R-BoundSupply @20
//~ UNCHECKED violation effect-row
extern "C" fn log_c(n: Int) -> Int { n }
struct Noisy: destruct { n: Int } drop { log_c(self.n); () }
fn rt_m(m: Mutex[Noisy]) -> Int within realtime {
    destroy m;
    1
}
fn rt_p(p: Pool[Noisy]) -> Int within realtime {
    destroy p;
    2
}
fn main[al: Alloc]() -> Int {
    let p = pool[al]();
    let _g = gen_new(p, Noisy { n: 2 });
    rt_m(mutex(Noisy { n: 1 })) +% rt_p(p)
}
