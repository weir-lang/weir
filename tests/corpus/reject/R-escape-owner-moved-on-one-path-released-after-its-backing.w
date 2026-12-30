// corpus.md §5.K.17 R-escape-owner-moved-on-one-path-released-after-its-backing ❌ R-Escape: an owner is moved on one path and drew its storage from an owner that ends before it: on the other path it is released through that (R-Escape clause 9, decision 17064)
//~ ERROR R-Escape @15
//~ UNCHECKED violation region-liveness
fn main[al: Alloc quiet]() -> Int {
 let a = arena[al]();
 let k = None<Arena>();
 with a {
 let b = arena[a.alloc]();
 let z = 0;
 let r = alloc_ref(b, 1);
 if false { let y = k; } else { k = Some<Arena>(b) }
 };
 destroy a;
 1
}
