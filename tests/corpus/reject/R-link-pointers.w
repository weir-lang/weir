// corpus.md §5.W.27 R-link-pointers ❌ W-Link: a pointer crosses to C only to C storage, a view only of it, and a pointer C returns is `Ptr[foreign]`, never a Weir region's
// `Option<&P>` points at a struct that holds a `char`; a `Slice` of `char` holds Unicode scalar values; a result `Ptr[heap] u8`, or an `Option` of one, would claim C handed back a block of the root heap, which `Free` would then give back (R-Provenance clause 4). Only an `Option` is a nullable pointer: a struct of one type argument holding a pointer is Weir's layout, not C's pointer (line 15).
// (decision 5095; kills `src/check/driver.rs:308:51: replace && with || in c_nullable`, as of 7ff68178, under which any type of one argument read as an `Option` of it)
//~ ERROR W-Link @10
//~ ERROR W-Link @11
//~ ERROR W-Link @12
//~ ERROR W-Link @13
//~ ERROR W-Link @15
struct P: forget copy { a: i32, c: char }
extern "C" fn c_a(o: Option<&P>) -> i32 with {} link "c_a" { 0i32 }
extern "C" fn c_b(v: &Slice char) -> i32 with {} link "c_b" { 0i32 }
extern "C" fn c_c(n: i32) -> Ptr[heap] u8 with {} link "c_c" { ptr_null<u8>() }
extern "C" fn c_d(n: i32) -> Option<Ptr[heap] u8> with {} link "c_d" { None<Ptr[heap] u8> }
struct Wrap<T>: forget { v: T }
extern "C" fn c_e(w: Wrap<Ptr[heap] u8>) -> i32 with {} link "c_e" { 0i32 }
fn main() -> Int {
    let p = P { a: 1i32, c: 'p' };
    let w: Array[1] char = ['a'];
    let a = c_a(Some<&P>(&p)) +% c_b(array_view(&w));
    let c = if ptr_is_null(c_c(1i32)) { 0 } else { 1 };
    let d = match c_d(1i32) { Some(q) => 1, None => 0 };
    from<i32, Int>(a) +% c +% d
}
