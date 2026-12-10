// corpus.md §5.K.34 R-terminal-calls-canon-loop ❌ R-Conform: `run` installs a canonical handler whose clause loops
// As R-terminal-calls-handler-loop through `with l = canon Tick<Int>`: `diverge` reaches through the clauses of every handler a `canon` declaration names for the effect. (kills `src/check/index.rs:1330:21: delete match arm ExprKind::WithCanon{effect, ..} in call_graph`)
//~ ERROR R-Conform @10
//~ UNCHECKED inconclusive fuel
fn index[p: Panic](i: Int) -> Int { if i >= 3 { p.panic("oob") } else { i } }
effect Tick<Self_> { tail op tick(__self: &Self_) -> Unit; }
handler Looper for Tick<Int> { tail tick(__self: &Int) { loop {} } }
canon Tick<Int> = Looper;
fn run() -> Unit { let x = 1; with l = canon Tick<Int> { l.tick(&x) } }
handler Spin[f: Fatal] for Panic { terminal panic(m: Str) { run(); f.fatal(m) } }
fn main[f: Fatal]() -> Int { with s = Spin[f] { index[s](7) } }
