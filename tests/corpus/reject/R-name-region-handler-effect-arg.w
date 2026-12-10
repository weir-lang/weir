// corpus.md §5.D.1 R-name-region-handler-effect-arg ❌ W-Name: the effect instance a handler handles names only its own region binders
// `handler H for Get<Ref[zz] Int>` names a region the handler does not bind; its effect arguments are a written type like any other (core.md W-Name clause 2, R-Home clause 14). Before decision 695 they were never checked for regions, and the instance's key carried `zz`.
//~ ERROR W-Name @5
effect Get<T> { tail op get() -> Int; }
handler H for Get<Ref[zz] Int> { tail get() { 1 } }
fn main() -> Int { 1 }
