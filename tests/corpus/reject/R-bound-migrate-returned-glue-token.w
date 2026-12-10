// corpus.md §5.K.33 R-bound-migrate-returned-glue-token ❌ R-Bound, R-Migrate, R-UnusedCap: a live value's drop glue holds its capability across a migration even when this code never destroys it Its vehicle suspends on a `WorkStealing` that `main` installs (decision 13640).
// (kills `src/check/edges.rs:1792:16: delete ! in Checker<'p>::held_tokens`) `mk` holds `g`, whose glue uses `l`, across `io.readable()` and returns it: `l` must be portable (`mk` narrows to `l: shared`, so supplying the exclusive `HLg` is R-Bound), besides the R-Migrate at the call, whose later `destroy g` uses `lg`. Migration monitor.
//~ ERROR R-UnusedCap @10
//~ ERROR R-Bound @17
//~ ERROR R-Migrate @17
//~ UNCHECKED violation migration
effect Lg { tail op log(m: Str) -> Unit; }
handler HLg(mut n: Int) for Lg { tail log(m: Str) { self.n = self.n +% 1 } }
struct G: destruct { m: Str } drop[l: Lg] { l.log(self.m) }
fn mk[l: Lg, mv: Io]() -> G {
    let g = G { m: "x" };
    shield { mv.readable() };
    g
}
fn main() -> Int { with mv = WorkStealing {
    with lg = HLg(0) {
        let g = mk[lg, mv]();
        destroy g;
        1
    }
} }
