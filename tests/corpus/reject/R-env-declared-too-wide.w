// corpus.md §5.K.4 R-env-declared-too-wide ❌ R-Envelope The declared envelope {A} exceeds what R-Edge admits at the call of `f` (R-Envelope)

// --- shared setup ---
struct Tok: linear {}
fn finish(t: Tok) -> Unit { discard t }
fn parse[t: Throw](x: Int) -> Int { if x < 0 { t.throw("bad input") } else { x } }
// --- case ---

// `edges {A, S}` is the omitted component, so the declared envelope that R-Edge narrows is a proper subset: `{A}`, whose A the `Tok` held across the call rules out.
//~ ERROR R-Envelope @12
//~ UNCHECKED violation linear
fn with_tok(f: fn(Int) -> Int within edges {A}) -> Int { let t = Tok {}; let r = f(1); finish(t); r }
fn main[t: Throw]() -> Int { with_tok(|x: Int| -> Int { parse[t](0 -% x) }) }
//| fn with_tok(f: fn(Int) -> Int within edges {A}) -> Int { let t = Tok {}; let r = f(1); finish(t); r }
//| fn main[t: Throw]() -> Int { with_tok(|x: Int| -> Int { parse[t](0 - x) }) }
