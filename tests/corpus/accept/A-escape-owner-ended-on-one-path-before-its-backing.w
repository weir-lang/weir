// corpus.md §5.K.17 A-escape-owner-ended-on-one-path-before-its-backing ✅ the same, where every path ends it before (decision 17064)
//~ OUTCOME value 1
fn main[al: Alloc quiet]() -> Int {
 let a = arena[al]();
 let k = None<Arena>();
 with a {
 let b = arena[a.alloc]();
 
 let r = alloc_ref(b, 1);
 k = Some<Arena>(b)
 };
 if 1 < 2 { destroy k; destroy a } else { destroy k };
 1
}
