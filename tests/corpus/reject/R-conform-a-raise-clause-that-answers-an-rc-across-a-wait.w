// corpus.md §5.K.208 R-conform-a-raise-clause-that-answers-an-rc-across-a-wait ❌ R-Conform, W-Abort, W-Move: `fail` is `fallible` and its clause `raise`, which has no `abort`: the `Rc` that it would hand over crosses no wait, and what is told besides is the use of `r` after its `destroy`
// Found by breaking the self-hosted check: with a mutant of `cuts` (moves.weir) it told otherwise, and no other case showed it.
//~ ERROR R-Conform @8
//~ ERROR W-Abort @8
//~ ERROR W-Move @13
//~ UNCHECKED violation ambient
effect E { fallible op fail() -> Unit; }
handler F[al: Alloc[heap]] for E { raise fail() { abort(rc[al](7)) } }
fn run[mv: Io](f: fn() -> Unit) -> Unit { f() on_abort { shield { mv.readable() }; } }
fn main[al: Alloc, fr: Free]() -> Int { with mv = WorkStealing {
    let r = with e = F[al] { run[mv](|| -> Unit { e.fail() }); rc[al](0) };
    destroy[fr] r;
    let v = *r;
    v
} }
