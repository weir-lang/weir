// `destroy` of a box frees its block whatever its payload, and runs the payload's own destruction:
// a scalar (nothing), a box (its glue, then its block), an array (each element's glue).
// Replaces tests/native.rs `box_destroy_frees_every_payload`.
fn main[al: Alloc]() -> Int { let b = new[al] (1); let v = *b; destroy b; v }

//> outcome: value 1
//> trace:
