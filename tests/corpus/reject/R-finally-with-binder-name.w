// corpus.md §5.L.5 R-finally-with-binder-name ❌ W-Name

// A `finally` without a binder names the `with` site's binder `lg`, which is not in its scope. `finally` without a binder cannot name its own capability by the `with` site's binder: the handler's meaning may not depend on how a use site spells it.
//~ ERROR W-Name @7
//~ UNCHECKED ill-formed
effect Log { tail op log(m: Str) -> Unit; }
handler Logger for Log { tail log(m: Str) { event(m) } finally { lg.log("bye") } }
fn main() -> Unit { with lg = Logger { lg.log("hi") } }
