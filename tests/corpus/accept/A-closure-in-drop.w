// corpus.md §5.K.4 A-closure-in-drop ✅ R-DropRow A closure inside drop glue reads the dying value through `self`


//~ OUTCOME value ()
//~ TRACE drop
struct G: destruct { n: Int } drop { let f = || -> Int { self.n }; let x = f(); event("drop") }
fn main() -> Unit { let g = G { n: 1 }; destroy g }
//| struct G: destruct { n: Int } drop { let f = || -> Int { self.n }; let x = f(); event("drop") }
//| fn main() -> Unit { let g = G { n: 1 }; destroy g }
