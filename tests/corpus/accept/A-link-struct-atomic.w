// corpus.md §5.W.27 A-link-struct-atomic ✅ W-Link: a borrow of a struct whose every field is C storage crosses as its address, laid out as C lays it out, and a borrow of an `Atomic` of a number as that number's
// `Tm` is glibc's `struct tm`: nine `int`s, a `long` after four bytes of padding, a pointer. `gmtime_r` fills it for second 0, a Thursday; `bzero` clears the cell.
//~ OUTCOME value 7014000
struct Tm: forget {
    sec: i32, min: i32, hour: i32, day: i32, month: i32, year: i32, weekday: i32, yearday: i32, dst: i32,
    gmtoff: Int, zone: usize
}
extern "C" fn c_gmtime(at: &Int, tm: &mut Tm) -> Ptr[foreign] u8 with {} link "gmtime_r" {
    (*tm).sec = 0i32;
    (*tm).day = 1i32;
    (*tm).year = 70i32;
    (*tm).weekday = 4i32;
    (*tm).gmtoff = 0;
    ptr_from_addr<u8>(64usize)
}
extern "C" fn c_bzero(cell: &Atomic[u32], n: usize) -> Unit with {} link "bzero" { atomic_store(cell, 0u32, SeqCst) }
fn main() -> Int {
    let tm = Tm {
        sec: 9i32, min: 0i32, hour: 0i32, day: 0i32, month: 0i32, year: 0i32, weekday: 0i32, yearday: 0i32, dst: 0i32,
        gmtoff: 5, zone: 0usize
    };
    let at = 0;
    let p = c_gmtime(&at, &mut tm);
    let cell = atomic(7u32);
    c_bzero(&cell, 4usize);
    let date = from<i32, Int>(tm.year) *% 100 +% from<i32, Int>(tm.day) *% 10 +% from<i32, Int>(tm.weekday);
    if ptr_is_null(p) { 0 } else { date *% 1000 +% tm.gmtoff +% from<i32, Int>(tm.sec) +% from<u32, Int>(atomic_load(&cell, SeqCst)) }
}
