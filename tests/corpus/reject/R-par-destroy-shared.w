// corpus.md §5.K.18 R-par-destroy-shared ❌ R-Par

// H15 (decision 282): two `par` branches each `destroy` `ready`, a clause local they share; R-Par counted moves, not consuming forms (object-liveness monitor).
//~ ERROR R-Par @8
//~ UNCHECKED violation object-liveness
effect E { tail op run() -> Int; }
handler C[th: Threads] for E shared cross {
    tail run() { let ready = atomic(false); let out = atomic(0); par[th] i in 0..2 { destroy ready; atomic_store(&out, 1, SeqCst) }; atomic_load(&out, SeqCst) }
}
fn main[th: Threads]() -> Int { with c = C[th] { c.run() } }
