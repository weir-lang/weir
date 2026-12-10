// corpus.md §5.K.147 A-held-move-guard-names-outer-not-param ✅ a `move(…)` list's guard runs where the task starts, under none of the literal's parameters: its `q` is `go`'s parameter, which the literal captures, though the literal's own parameter is spelled `q` too (decision 7749; value 0)

// `Free::expr` walks the literal's body under its parameters and its start guards outside them (`check::free_names_of`), and `task_start` checks each guard in the literal's context, which holds what it captures. With the guards walked under the parameters too, the literal took no `q` from `go`, and the guard's `*q` was W-Name (`q` is not a value in scope): the landing pass of decision 7746 left that mutant unkilled (mutants.land/883364ec-7fe277dc.txt). `go` is checked under its bound though nothing calls it (R-Bound).
//~ OUTCOME value 0
effect Exec { tail op spawn(f: held fn(Int) -> Unit) -> Unit; }
struct Tok: linear { n: Int }
fn go[ex: Exec](q: &Int) -> Unit {
    let t = Tok { n: 1 };
    ex.spawn(move(t on_abort { let y = *q; discard t }) |q: Int| -> Unit { discard t })
}
fn main() -> Int { 0 }
