// corpus.md §5.V R-relaxed-publish ❌ R-Par
// Without M3's `unsafe`, written as a `shared cross` handler whose `par` branch 0 writes plain `data` and publishes `ready` with `Relaxed`, while branch 1 loads `ready` with `Relaxed` and reads `data` (core.md §8.16, systems.md §4.6). `Relaxed` creates no happens-before edge, so on the path where branch 1 sees `true` the monitor reports `violation data-race`.
//~ ERROR R-Par @12
//~ UNCHECKED violation data-race
effect E { tail op run() -> Int; }
handler C[th: Threads] for E shared cross {
    tail run() {
        let ready = atomic(false);
        let data = 0;
        par[th] i in 0..2 {
            if i == 0 {
                data = 42;
                atomic_store(&ready, true, Relaxed)
            } else if atomic_load(&ready, Relaxed) {
                let y = data;
                ()
            } else {
                ()
            }
        };
        data
    }
}
fn main[th: Threads]() -> Int { with c = C[th] { c.run() } }
