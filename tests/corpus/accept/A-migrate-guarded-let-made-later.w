// corpus.md §5.K.207 A-migrate-guarded-let-made-later ✅ R-Migrate: a value that a guarded `let` makes after the `with` of an executor is no part of what a suspension inside held
// Without the `on_abort` it is the same program to a reader; the guard is walked twice. Value 2.
//~ OUTCOME value 2
fn wait[io: Io]() -> Unit { io.readable() }
fn main[al: Alloc]() -> Int {
    let b = 2;
    with io = WorkStealing { wait[io]() };
    let v = rc[al](b) on_abort { event("undone") };
    let n = *v;
    destroy v;
    n
}
