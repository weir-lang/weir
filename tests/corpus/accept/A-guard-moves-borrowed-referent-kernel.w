// corpus.md §5.L.4 A-guard-moves-borrowed-referent-kernel ✅ The guarded block may move what a borrow the guard names refers to: the guard holds only the locals it names
// Decision 3537's class: the guard names `q`, not `y`, so the block may move `y`; whether the guard's read of `q` is live is checked at each abort point (there is none). check₂ holds only the guard's names (`fv g`), not `guardNames`' referents, as weir and KW.check do.
//~ OUTCOME value ()
struct S: forget {}
handler Catch for Throw { raise throw(m: Str) { () } }
fn peek(x: &S) -> Unit { () }
fn main() -> Unit {
    with c = Catch {
        let y = S {};
        let q = &y;
        { let z = y; () } on_abort { peek(q) };
        ()
    }
}
