// corpus.md §5.W A-panic-detail-caught ✅ R-PanicSite: a `raise` handler that catches a `panic_detail` answers the message alone, so the detail, here a view of a local array the unwind ends, never reaches it (decision 4885)
// What `std::panic::catch_panic` and `std::test::expect_panic` answer for a failing `assert_eq`: `assert_eq failed`, its values only in the root's halt.
//~ OUTCOME value 16
//~ TRACE assert_eq failed
handler Catch for Panic {
    raise panic(m: Str) { event(m); str_len(m) }
}
fn fail[p: Panic]() -> usize {
    let b = array_repeat(0u8, 16);
    let n = put_str[p](array_view_mut(&mut b), 0usize, "left 1, right 2");
    panic_detail[p]("assert_eq failed", slice[p](array_view(&b), 0usize, n))
}
fn main() -> usize {
    with p = Catch { fail[p]() }
}
