// corpus.md §5.W A-lit-fixed-sites ✅ R-IntLit
// An unsuffixed literal takes the fixed width its context expects at each site: a `let` annotation, a parameter, a struct field, an enum payload, a `break` value, the other operand of `+%` and of `==`, and a generic type argument. Every `u8` site wraps (`250 +% 5 +% 7 +% 1` is `7`), so `ok == 7u8` holds (value 1).
//~ OUTCOME value 1
struct Pt: forget copy { x: u8, y: i16 }
enum Tag: forget copy { Small(u8), Big(u64) }
fn take(a: u8) -> u8 { a }
fn mk() -> Pt { Pt { x: 7, y: 3 } }
fn tag(n: u8) -> Tag { Small(n) }
fn id<T: forget copy>(x: T) -> T { x }
fn brk() -> u8 {
    let x: u8 = loop { break 250 };
    x
}
fn main() -> Int {
    let a: u8 = 250;
    let b = take(5);
    let p = mk();
    let c: u16 = 65535;
    let t = tag(9);
    let g = id<u8>(3);
    let k = brk();
    let ok = a +% b +% p.x +% 1;
    if ok == 7u8 { 1 } else { 0 }
}
