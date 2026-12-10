// corpus.md §5.O.8 R-migrate-box-field-free-token ❌ R-Migrate: its vehicle suspends on a `WorkStealing` that `main` installs (decision 13640).

// `struct Q: destruct { b: Box[home] P }` live across the suspension: destroying `q` reclaims its field's box through `fr` (migration monitor). The box is a field of the live `q`: destroying `q` reclaims it through the exclusive `fr`, resolved at the `destroy`.
//~ ERROR R-Migrate @12
//~ UNCHECKED violation migration
struct P: forget { x: Int }
handler MyFree[b: Free](tag: Int) for Free region b { tail free(p: Mem[_]) { event("free"); b.free(p) } }
struct Q: destruct { b: Box[home] P }
fn main[a: Alloc, f: Free]() -> Int { with mv = WorkStealing {
    with fr = MyFree[f](0) {
        let q = Q { b: new[a] P { x: 1 } };
        shield { mv.readable() };
        destroy q;
        1
    }
} }
