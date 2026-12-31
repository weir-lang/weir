// corpus.md §5.R.8 A-io-resolve ✅ `op_resolve` writes a host's addresses, 24 bytes each at port 0, and answers how many. An address as text is its own; `localhost` has at least one, a loopback; what looks like an address and is none has no host (2), a name with a NUL in it is `EINVAL` (22), and one record's room is too little for two and none for one (34)
// Alike on every device: on a real one the host's own table says which of 127.0.0.1 and ::1
// `localhost` is, so the case asks only for a loopback.
//~ OUTCOME value 0
fn check(got: Int, want: Int, what: Str) -> Unit { if got == want { () } else { event(what) } }
fn count(r: Result<usize, Int>) -> Int { match r { Ok(n) => wrap<usize, Int>(n), Err(e) => 0 -% e } }
fn asked[sy: Sys](name: &Slice u8, b: &mut Slice u8) -> Int { count(sys_run[sy](op_resolve(name, b))) }
fn octet(b: &Slice u8, i: usize) -> Int { if i < b.len { wrap<u8, Int>(load_le<u8>(b, i)) } else { 0 -% 1 } }
fn same(got: &Slice u8, want: &Slice u8) -> Bool {
    let ok = true;
    for i in 0usize..24usize { if octet(got, i) == octet(want, i) { () } else { ok = false } };
    ok
}
fn loopback(b: &Slice u8) -> Bool {
    if same(b, b"\x04\x00\x00\x00\x7f\x00\x00\x01\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00") { true }
    else { same(b, b"\x06\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x01\x00\x00\x00\x00") }
}
fn main[sy: Sys]() -> Int {
    let b: Array[240] u8 = array_repeat(7u8, 240);
    let all = array_view_mut(&mut b);
    check(asked[sy](b"127.0.0.1", all), 1, "an address");
    check(if loopback(slice(&*all, 0, 24)) { 1 } else { 0 }, 1, "its record");
    check(octet(&*all, 24), 7, "what follows it");
    check(asked[sy](b"::1", all), 1, "an IPv6 address");
    check(if loopback(slice(&*all, 0, 24)) { 1 } else { 0 }, 1, "its record");
    check(asked[sy](b"2001:DB8::192.0.2.33", all), 1, "a long one");
    check(if same(slice(&*all, 0, 24), b"\x06\x00\x00\x00\x20\x01\x0d\xb8\x00\x00\x00\x00\x00\x00\x00\x00\xc0\x00\x02\x21\x00\x00\x00\x00") { 1 } else { 0 }, 1, "its record");
    let n = asked[sy](b"localhost", all);
    check(if n >= 1 { 1 } else { 0 }, 1, "localhost");
    check(if loopback(slice(&*all, 0, 24)) { 1 } else { 0 }, 1, "a loopback");
    check(asked[sy](b"127.0.0.1", slice_mut(all, 0, 23)), 0 -% 34, "no room");
    check(asked[sy](b"127.0.0.1", slice_mut(all, 0, 24)), 1, "its room");
    check(asked[sy](b"", all), 0 -% 2, "no name");
    check(asked[sy](b"127.0.0.256", all), 0 -% 2, "an octet too large");
    check(asked[sy](b"127.1", all), 0 -% 2, "a short address");
    check(asked[sy](b"0x7f000001", all), 0 -% 2, "a number");
    check(asked[sy](b"1:2:3", all), 0 -% 2, "too few groups");
    check(asked[sy](b"1::2::3", all), 0 -% 2, "two gaps");
    check(asked[sy](b"local\x00host", all), 0 -% 22, "a NUL");
    0
}
