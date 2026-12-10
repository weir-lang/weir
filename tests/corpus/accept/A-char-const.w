// corpus.md §5.W.26 A-char-const ✅ W-Const: `char` is frozen, so a `const` holds one, alone or in a `forget` struct
// `SEP` is `'λ'` (955) and `P.hi` is `'😀'` (128512); `955 + 128512 = 129467` (systems.md §23.1, decision 4890).
//~ OUTCOME value 129467
struct P: forget copy { lo: char, hi: char }
const SEP: char = 'λ';
const PAIR: P = P { lo: 'a', hi: '😀' };
fn main() -> Int {
    from<char, Int>(SEP) +% from<char, Int>(PAIR.hi)
}
//| const SEP: char = 'λ';
//| Int::from(SEP) +% Int::from(PAIR.hi)
