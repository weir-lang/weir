// corpus.md §5.L.3 R-migrate-callee-closure ❌ R-Migrate: its vehicle suspends on a `WorkStealing` that `main` installs (decision 13640).

// The callee is called after its argument runs, so closure `f`, which captures an `Rc`, is live while `wait` migrates the task (migration monitor).
//~ ERROR R-Migrate @10
//~ UNCHECKED violation migration
fn wait[mv: Io]() -> Unit { shield { mv.readable() } }
fn main[alloc: Alloc, fr: Free]() -> Int { with mv = WorkStealing {
    let c = rc[alloc](1);
    let f = |u: Unit| -> Int { *c };
    let x = f(wait[mv]());
    destroy c;
    x
} }
//| let c = rc[alloc](1); let f = |u: Unit| -> Int { *c }; let x = f(wait()); destroy c; x
