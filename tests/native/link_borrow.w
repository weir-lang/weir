// A linked extern's `Option` of a borrow is its pointer, a null niche (decision 12002): `strtol`'s end pointer as `Some(&mut e)`, which C writes and the model leaves, and as `None`.
extern "C" fn c_strtol(s: Str, end: Option<&mut Ptr[foreign] u8>, base: i32) -> Int with {} link "strtol" {
    let b = str_bytes(s);
    let n = bytes_len(b);
    let neg = match byte_get(b, 0usize) { Some(c) => c == 45u8, None => false };
    let i = if neg { 1usize } else { 0usize };
    let v = 0;
    loop {
        let c = match byte_get(b, i) { Some(c) => c, None => 0u8 };
        if i >= n {
            break
        } else if c < 48u8 {
            break
        } else if c > 57u8 {
            break
        } else {
            v = v *% from<i32, Int>(base) +% from<u8, Int>(c -% 48u8);
            i = i +% 1usize
        }
    };
    if neg { 0 -% v } else { v }
}
fn main() -> Int {
    let e: Ptr[foreign] u8 = ptr_from_addr<u8>(0usize);
    let a = c_strtol("-334", Some<&mut Ptr[foreign] u8>(&mut e), 10i32);
    let b = c_strtol("77", None<&mut Ptr[foreign] u8>, 10i32);
    a +% b *% 1000
}
