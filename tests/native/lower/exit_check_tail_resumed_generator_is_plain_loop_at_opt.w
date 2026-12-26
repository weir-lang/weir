// Exit check (M5 Phase 2): a k4-shaped generator, a `linear` `yield` resumed in tail position
// inside a loop, is a plain loop at `-O2`: the step function is inlined into its `with`'s drive
// loop, so no `switch` on the frame's state tag and no indirect call remains.
// Replaces tests/native.rs `exit_check_tail_resumed_generator_is_plain_loop_at_opt`.
effect Yield { linear op yield(x: u64) -> Unit; tail op total() -> u64; }
handler Hash(mut acc: u64) for Yield {
    linear yield(x: u64) cont k { self.acc = self.acc *% 31u64 +% x; resume k(()) }
    tail total() { self.acc }
}
fn main() -> u64 {
    let n = if coin() { 100u64 } else { 10u64 };
    with g = Hash(0u64) {
        let i = 0u64;
        loop {
            if i == n { break () } else { () };
            g.yield(i);
            i = i +% 1u64
        };
        g.total()
    }
}

//> outcome: value 910698096645
//> trace:
