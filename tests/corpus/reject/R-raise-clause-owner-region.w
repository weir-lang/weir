// corpus.md §5.K.6 R-raise-clause-owner-region ❌ R-Escape, R-HandOut

// A `raise` clause's value becomes the `with`'s, but it names the region of the clause's own owner parameter `a`, which ends with the clause (decision 261; a hand-out, R-HandOut clause 2, since decision 3660, beside R-Escape at the uses of `a`, whose referent lies in the unwound frame). Region-liveness monitor.
//~ ERROR R-Escape @9
//~ ERROR R-HandOut @9
//~ UNCHECKED violation region-liveness
struct P: forget { x: Int }
effect Boom { raise op boom(a: Arena) -> !; }
handler H for Boom { raise boom(a: Arena) { alloc_ref(a, P { x: 3 }) } }
fn main[al: Alloc]() -> Int {
    let r = with b = H { b.boom(arena[al]()) };
    r.x
}
