// corpus.md §5.O.8 R-migrate-box-free-token ❌ R-Migrate: its vehicle suspends on a `WorkStealing` that `main` installs (decision 13640).

// `destroy b` reclaims a box with `free⟨_⟩`, which resolves lexically to `fr`, an exclusive `MyFree`; `b` is live across a suspension on `WorkStealing`. The reclaim of a live value counts among the tokens of the suspension state, as its drop glue does (migration monitor).
//~ ERROR R-Migrate @11
//~ UNCHECKED violation migration
struct P: forget { x: Int }
handler MyFree[b: Free](tag: Int) for Free region b { tail free(p: Mem[_]) { event("free"); b.free(p) } }
fn main[a: Alloc, f: Free]() -> Int { with mv = WorkStealing {
    with fr = MyFree[f](0) {
        let b = new[a] P { x: 1 };
        shield { mv.readable() };
        let m = b.x;
        destroy b;
        m
    }
} }
//| struct P: forget { x: Int }
//| handler MyFree[b: Free](tag: Int) for Free in b { tail free(p: Mem) { event("free"); b.free(p) } }
//| fn main[a: Alloc, f: Free]() -> Int {
//|     with fr = MyFree[f](0) {
//|         let b = new[a] P { x: 1 };
//|         shield { mv.readable() };
//|         let m = b.x;
//|         destroy b;
//|         m
//|     }
//| }
