// A field a `drop` block moves on some paths runs its own glue on the others, by whatever the paths
// part: a branch, a `return`, a loop, a `with` body, a guard; and one it stores again is destroyed
// after the block.
// Replaces tests/native/cleanup.rs `drop_block_moves_a_field_by_path`.
struct S: destruct { keep: Bool, b: Box[home] Int } drop[f: Free[home]] { if self.keep { return } else { () }; let b = self.b; destroy[f] b }
            fn main[al: Alloc]() -> Int { for i in 0..10 { let s = S { keep: i < 5, b: new[al] (i) }; destroy s }; 1 }

//> outcome: value 1
//> trace:
