// corpus.md §5.W.26 R-char-sat ❌ W-Type: `sat` into `char` is no conversion: `try_from` tests the value
//~ ERROR W-Type @5
// Static only (systems.md §23.2, decision 4890).
fn main() -> Int {
    let x = sat<u32, char>(65u32);
    0
}
//| let x = 65u32.sat::<char>();
