// corpus.md §5.K.208 R-init-an-out-field-set-by-a-guard-inside-a-handler ❌ R-Init: the guard sets `p.g` only where `may` aborts, so past the `with` it is set on one path; and `init` ends with `p.g` unset
// Found by breaking the self-hosted check: with a mutant of `differs` (flow.weir) it told otherwise, and no other case showed it.
//~ ERROR R-Init @11
//~ ERROR R-Init @16
//~ UNCHECKED outcome
struct G: destruct { v: Int } drop {}
struct D: destruct { g: G }
handler Catch for Throw { raise throw(x: Str) {} }
fn may[t: Throw](b: Bool) -> Unit { if b { t.throw("m") } else {} }
fn init(p: &out D, b: Bool) -> Unit {
    with t = Catch {
        may[t](b) on_abort {
            p.g = G { v: 2 };
        }
    };
}
fn main() -> Int { 0 }
