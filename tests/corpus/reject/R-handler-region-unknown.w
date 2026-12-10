// corpus.md §5.L.12 R-handler-region-unknown ❌ W-Name

// `region p` names the capability parameter whose region the handler serves; `Pool` has none.
//~ ERROR W-Name @6
//~ UNCHECKED ill-formed
handler Pool for Free region p { tail free(p: Mem[_]) { discard p } }
fn main() -> Unit { with p = Pool { () } }
//| handler Pool for Free in p { tail free(p: Mem) { () } }
//| fn main() -> Unit { with p = Pool { () } }
