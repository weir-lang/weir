// corpus.md §5.W.26 R-char-arith ❌ W-Type: there is no arithmetic on `char`: compute on `from<char, u32>(c)`
//~ ERROR W-Type @5
// Static only (systems.md §23.2, decision 4890).
fn main() -> Int {
    let x = 'a' +% 1;
    0
}
//| let x = 'a' + 1;
