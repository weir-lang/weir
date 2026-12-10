// corpus.md §5.L.3 R-allocref-field-migrate ❌ R-Migrate: its vehicle suspends on a `WorkStealing` that `main` installs (decision 13640).

// A literal placed by `alloc_ref` is checked like any operand: field `y` reads `c` after field `x` migrated the task (migration monitor).
//~ ERROR R-Migrate @11
//~ UNCHECKED violation migration
fn wait[mv: Io]() -> Unit { shield { mv.readable() } }
struct P: forget { x: Unit, y: Int }
fn main[al: Alloc, fr: Free]() -> Int { with mv = WorkStealing {
    let a = arena[al]();
    let c = rc[al](1);
    let r = alloc_ref(a, P { x: wait[mv](), y: *c });
    destroy c;
    r.y
} }
//| let r = alloc_ref(a, P { x: wait(), y: *c });
