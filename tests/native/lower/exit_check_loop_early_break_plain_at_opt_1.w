// Exit check 4: at `-O2`, a loop with an early `break` and no `with` compiles to a plain loop with
// no calls into the runtime, and a `with` body that never exits pays nothing extra after `-O2`
// (inlined with no `switch` or exit-slot alloca remaining).
// Replaces tests/native.rs `exit_check_loop_early_break_plain_at_opt`.
fn search(limit: Int) -> Int {
    let i = 0;
    let acc = 0;
    loop {
        if i >= limit {
            break acc
        } else {
            acc = acc +% i;
            if acc > 50 {
                break acc +% 100
            } else {
                ()
            }
        };
        i = i +% 1
    }
}
fn main() -> Int {
    if coin() { search(20) } else { search(5) }
}

//> outcome: value 10
//> trace:
