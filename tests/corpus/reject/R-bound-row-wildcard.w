// corpus.md §5.P R-bound-row-wildcard ❌ R-Bound: capabilities supplied for wildcard rows (`row {names any ground {halt}}`, `row {names except {Stdout} ground {}}`) whose clause rows exceed them, one by a ground atom, one by an excepted effect

// As A-bound-row-wildcard, but `main` hands `relay` the root `Alloc`, whose clause row `{heap, block, halt}` charges ground atoms the wildcard excludes, and `note` a `Log` handler that writes to `Stdout`, the effect its wildcard excepts.
//~ ERROR R-Bound @16
//~ ERROR R-Bound @17
//~ UNCHECKED violation effect-row
struct V: forget { x: Int }
effect Log { tail op log(x: Int) -> Unit; }
handler Echo[o: Stdout] for Log { tail log(x: Int) { o.write("x") } }
fn render(acc: &mut Int, f: fn(Int) -> Int) -> Unit within realtime { *acc = f(*acc) }
pub fn relay[al: Alloc terminates row {names any ground {halt}}](acc: &mut Int) -> Unit {
    render(acc, |x: Int| -> Int { let b = new[al] V { x: x }; let r = b.x; forget b; r })
}
pub fn note[l: Log row {names except {Stdout} ground {}}](x: Int) -> Unit { l.log(x) }
fn main[al: Alloc, o: Stdout]() -> Int { let a: Int = 1;
    relay[al](&mut a);
    with e = Echo[o] { note[e](a) };
    a
}
//| pub fn note(x: Int) with Log row {names except {Stdout} ground {}} { log(x) }
//| with Echo { note(a) }   // Echo writes to Stdout
