// Array panic sites natively (`arrays.rs`), one `coin()` each: `array_get[p]` at `n`,
// `array_replace[p]` far past it, `array_ref[p]` and `array_mut[p]` one past the end, and any
// index of an empty array; with every coin false, the value.
fn at(c: Bool, good: usize, bad: usize) -> usize { if c { bad } else { good } }

fn main[p: Panic]() -> Int {
    let xs = [10i16, 20i16, 30i16, 40i16];
    let a = from<i16, Int>(array_get[p](&xs, at(coin(), 3usize, 4usize)));
    let b = from<i16, Int>(array_replace[p](&mut xs, at(coin(), 0usize, 1000000usize), 1i16));
    let cr = array_ref[p](&xs, at(coin(), 1usize, 4usize));
    let c = from<i16, Int>(*cr);
    let m = array_mut[p](&mut xs, at(coin(), 2usize, 4usize));
    *m = 5i16;
    let none: Array[0] f64 = array_repeat(1.0, 0usize);
    let d = if coin() { if array_get[p](&none, 0usize) > 0.0 { 1 } else { 2 } } else { 0 };
    a +% b *% 100 +% c *% 10000 +% from<i16, Int>(array_get(&xs, 2usize)) *% 1000000 +% d
}
