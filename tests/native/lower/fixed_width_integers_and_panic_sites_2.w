// Replaces tests/native.rs `fixed_width_integers_and_panic_sites_differential`.
handler CatchI32 for Panic {
    raise panic(m: Str) { event(m); 0i32 -% 1i32 }
}
fn main[pn: Panic, f: Fatal, at: Signal, pr: Process]() -> i32 {
    if coin() {
        if coin() {
            // Root Panic fatal trap on signed MIN / -1
            let min_i32: i32 = 0i32 -% 2147483647i32 -% 1i32;
            return div[pn](min_i32, 0i32 -% 1i32)
        } else {
            // PanicIsFatal trap on unwrap None
            return with p = PanicIsFatal[f] {
                unwrap<i32>[p](None<i32>)
            }
        }
    } else if coin() {
        // RtFailsafe trap on overflow
        return with p = RtFailsafe[at, pr] {
            mul[p](100000i32, 100000i32)
        }
    } else {
        let c1 = with p = CatchI32 { add[p](2000000000i32, 1000000000i32) };
        let c2 = with p = CatchI32 { sub[p](0i32 -% 2000000000i32, 1000000000i32) };
        let c3 = with p = CatchI32 { rem[p](10i32, 0i32) };
        let c4 = with p = CatchI32 { expect<i32>[p](checked_div(10i32, 0i32), "div_zero_opt") };
        let s_mul_pos = saturating_mul(100000i32, 100000i32);
        let s_mul_neg = saturating_mul(0i32 -% 100000i32, 100000i32);
        let chk_min = checked_rem(0i32 -% 2147483647i32 -% 1i32, 0i32 -% 1i32);
        let cm = match chk_min { Some(v) => v, None => 5i32 };
        c1 +% c2 +% c3 +% c4 +% (s_mul_pos +% s_mul_neg) +% cm
    }
}

//> outcome: value 0
//> trace: integer overflow, integer overflow, division by zero, div_zero_opt
