// corpus.md §5.P.2 A-bound-recursive-self-supply ✅ `fn r[t: Throw](n: Int, l: L) -> L` calls `r[t](n - 1, l)`, then holds the linear result across `t.throw`

// inference narrows `throw` to `terminal`, and in every later round the recursive call, checked from B₀ first, is an R-Bound constraint that quotes the bound's provenance. A summary's equality ignores provenance, so rounds end (decision 136); `Die` (`terminal`) satisfies the bound. Value 0. `r` holds linear `m` across `t.throw`, so inference narrows `throw` to `terminal`; its own recursive call, checked first, supplies `t` at B₀ against that bound, an R-Bound constraint quoting the bound's provenance. Rounds end because provenance is not part of a summary's equality (decision 136).
//~ OUTCOME value 0
struct L: linear { n: Int }
fn r[t: Throw](n: Int, l: L) -> L {
    if n > 0 {
        let m = r[t](n -% 1, l);
        if n > 5 { t.throw("big") } else { () };
        m
    } else { l }
}
handler Die[x: Process] for Throw { terminal throw(m: Str) { x.abort() } }
fn main[p: Process]() -> Int { with t = Die[p] { let l = r[t](2, L { n: 1 }); discard l; 0 } }
