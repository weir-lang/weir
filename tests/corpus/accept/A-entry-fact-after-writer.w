// corpus.md §5.W.3 A-entry-fact-after-writer ✅ R-EntryFact: an argument evaluated after the last argument whose evaluation may write stands for its term where it begins, as after `let` statements binding the earlier ones; a literal, a negative one included, or a `const` stands anywhere (decision 12440)
// `set(&mut j)` writes `j`, then `k` (under `requires`), the local `c`, the `const` `K` and the literal `1u32` are read where they begin; `first(2u32, set(&mut j))` reads its literal ahead of the writer, `first(K, set(&mut j))` its `const`, `neg(sub_proved(0i64, 1i64), …)` its negative literal, `-1`. Value 0 + 2 + 2 + 1 + 2 + 5 + 5 + 4 = 21.
//~ OUTCOME value 21
const K: u32 = 2u32;
fn set(p: &mut u32) -> u32 { *p = 9u32; 1u32 }
fn below(pad: u32, i: u32) -> u32 requires i < 3 { i }
fn first(i: u32, pad: u32) -> u32 requires i < 3 { i +% pad +% 2u32 }
fn neg(k: i64, pad: u32) -> u32 requires k < 0 { pad +% 3u32 }
fn go(k: u32) -> u32 requires k < 3 {
    let j = 0u32;
    let c = 2u32;
    let a = below(set(&mut j), k);
    let b = below(set(&mut j), c);
    let d = below(set(&mut j), 1u32);
    let e = below(set(&mut j), K);
    let f = first(2u32, set(&mut j));
    let h = first(K, set(&mut j));
    let g = neg(sub_proved(0i64, 1i64), set(&mut j));
    a +% b +% d +% e +% f +% h +% g
}
fn main() -> u32 { go(2u32) }
