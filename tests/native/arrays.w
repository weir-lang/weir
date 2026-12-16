// Inline arrays natively (`arrays.rs`): element reads, writes and borrows, `array_repeat` of 0,
// 1 and 1024 elements, a copy and a by-value parameter and result, arrays as struct fields, in
// an enum payload, in a box and in generic instances, a view through `std::slice` and
// `simd_load`, and arrays of `i16`, `u8`, `f64` and `Bool` beside other fields.
use std::slice::{index_checked as slice_get_checked, replace_at_checked as slice_replace_checked};
struct Grid: forget copy { tag: u8, cells: Array[3] i16, w: f64, on: Array[3] Bool }
struct Pair<T: copy>: forget copy { k: u8, a: Array[2] T }
enum Shape: forget copy { Dots(u8, Array[5] u8), Line(Array[2] f64) }

fn total(a: &Array[4] Int) -> Int {
    let s = 0;
    for i in 0usize..4usize { s = s +% array_get(a, i) };
    s
}

fn first<T: copy>(a: &Array[3] T) -> T { array_get(a, 0usize) }

fn second<T: copy>(p: &Pair<T>) -> T { array_get(&p.a, 1usize) }

fn bump(a: &mut Array[4] Int, i: usize) -> Unit {
    if i < 4usize {
        let r = array_mut(a, i);
        *r = *r +% 100;
    } else { () }
}

fn by_value(a: Array[4] Int) -> Array[4] Int {
    let b = a;
    let old = array_replace(&mut b, 0usize, 1000);
    bump(&mut b, 1usize);
    let _ = old;
    b
}

fn dots(s: Shape) -> Int {
    match s {
        Dots(k, d) => from<u8, Int>(k) +% from<u8, Int>(array_get(&d, 4usize)),
        Line(l) => if array_get(&l, 1usize) > 1.0 { 7 } else { 8 },
    }
}

fn main[al: Alloc, f: Free, p: Panic]() -> Int {
    let xs = [1, 2, 3, 4];
    bump(&mut xs, 2usize);
    let r = array_ref(&xs, 3usize);
    let t = total(&xs) +% *r;
    let ys = by_value(xs);
    let copied = xs;
    let u = total(&ys) *% 10 +% total(&copied);

    let none: Array[0] Int = array_repeat(5, 0usize);
    let one = array_repeat(7, 1usize);
    let big = array_repeat(3i64, 1024usize);
    let _ = array_replace[p](&mut big, 1023usize, 10i64);
    let bs = 0i64;
    for i in 0usize..1024usize { bs = bs +% array_get(&big, i) };
    let reps = from<i64, Int>(bs) +% array_get[p](&one, 0usize) +% total(&xs) -% total(&xs);
    let _ = none;

    let g = Grid { tag: 9u8, cells: [10i16, 20i16, 30i16], w: 2.5, on: [true, false, true] };
    let bx = new[al] Grid { tag: 1u8, cells: [5i16, 6i16, 7i16], w: 0.5, on: array_repeat(false, 3usize) };
    let gb = from<i16, Int>(array_get(&g.cells, 2usize)) +% from<u8, Int>(g.tag)
        +% from<i16, Int>(array_get[p](&(*bx).cells, 1usize)) +% from<u8, Int>((*bx).tag)
        +% if array_get(&g.on, 2usize) { 1000 } else { 0 }
        +% if array_get[p](&(*bx).on, 0usize) { 0 } else { 2000 };
    destroy[f] bx;

    let pr = Pair<i16> { k: 4u8, a: [11i16, 12i16] };
    let fl = [1.5, 2.5, 3.5];
    let bytes = [200u8, 201u8, 202u8];
    let gen = from<i16, Int>(second<i16>(&pr)) +% from<u8, Int>(first<u8>(&bytes))
        +% if first<f64>(&fl) < 2.0 { 300 } else { 0 };

    let sh = dots(Dots(3u8, [1u8, 2u8, 3u8, 4u8, 5u8])) +% dots(Line([0.5, 1.5]));

    let fs = [1i32, 2i32, 3i32, 4i32, 5i32];
    let v = array_view(&fs);
    let lanes = simd_load<Simd[4] i32>[p](v, 1usize);
    let w = array_view_mut(&mut xs);
    let was = slice_replace_checked<Int>[p](w, 0usize, 50);
    let view = from<i32, Int>(simd_reduce_add(lanes)) +% slice_get_checked<Int>[p](array_view(&xs), 0usize)
        +% was;

    t +% u +% reps +% gb +% gen +% sh +% view
}
