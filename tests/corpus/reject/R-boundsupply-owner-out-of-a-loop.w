// corpus.md §5.K.207 R-boundsupply-owner-out-of-a-loop ❌ R-BoundSupply: an owner is the value of a `loop`, and is handed to a function that runs within a limit its backing exceeds
// What a `break` carries out of a loop is the loop's value, backing and all.
//~ ERROR R-BoundSupply @7
//~ UNCHECKED violation effect-row
limit soft = names only {Alloc} ground {};
fn rt_p(p: &mut Pool[Int]) -> Int within soft { let g = gen_new(*p, 1); 1 }
fn main[al: Alloc]() -> Int { let p = loop { break { pool[al]() } }; let n = rt_p(&mut p);
 destroy p; n }
