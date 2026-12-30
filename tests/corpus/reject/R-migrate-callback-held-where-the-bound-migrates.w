// corpus.md §5.O.7 R-migrate-callback-held-where-the-bound-migrates ❌ R-Migrate: a function whose bound says `migrates` waits and then calls its callback, whose closure uses what its caller cannot let move
// Code is as portable as its type says, so the callee is told whatever the closure captured: the self-hosted checker left it to a caller, which says nothing of a capability it was given itself (R-Migrate clause 1, decision 17154).
//~ ERROR R-Migrate @5
//~ ERROR R-Migrate @6
fn late[mv: Io migrates](g: fn() -> Int) -> Int { mv.readable(); g() }
fn turns[mv: Io migrates](g: fn() -> Int) -> Int { let x = 0; for i in 0..2 { x = g(); mv.readable() }; x }
fn main() -> Int {
    let c = 1;
    with mv = WorkStealing { late[mv](|| -> Int { c }) +% turns[mv](|| -> Int { c }) }
}
