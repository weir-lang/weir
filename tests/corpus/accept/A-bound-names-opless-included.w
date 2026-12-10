// corpus.md §5.J A-bound-names-opless-included ✅ `names only {Marker}` admits a capability of `Sub`, a program effect including the op-less `Marker`
// `Marker` declares no op and includes none, so it is one op of its own (decision 5760); `Sub : Marker` declares none either, so its ops are `Marker`'s, held by inclusion as `{Alloc}` holds `free`.
//~ OUTCOME value 1
effect Marker { }
effect Sub : Marker { }
limit marked = names only {Marker};
pub fn f[reserve m: Sub]() -> Int within marked { 1 }
fn main() -> Int { 1 }
//| pub fn f() -> Int within marked with reserve Sub { 1 }
