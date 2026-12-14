// corpus.md §5.T A-take-apart-drop-glue ✅ W-Move clause 3: taking apart a struct that declares `drop` runs no glue for it, each binder owning its field: here two `Int`s (value 3, trace `end` with no `drop`)
// Until decision 14820 this was R-take-apart-drop-glue, W-Move ("its glue must run on the whole value", Rust's E0509), ill-formed unchecked. Core W checks no module for it, as for R-Linear clause 3; surface lowering admits it only in the file declaring the struct (surface.md §5 "Patterns").
//~ OUTCOME value 3
//~ TRACE end
struct G: destruct { n: Int, m: Int } drop { event("drop") }
fn main() -> Int {
    let g = G { n: 1, m: 2 };
    let s = match g { G(n, m) => n +% m };
    event("end");
    s
}
