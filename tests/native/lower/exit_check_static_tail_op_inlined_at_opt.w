// Roadmap exit check 2: at `-O`, a static `tail` op is inlined into its caller (no call to the
// clause function remains).
// Replaces tests/native.rs `exit_check_static_tail_op_inlined_at_opt`.
effect Math { tail op add_one(x: Int) -> Int; }
handler Adder(delta: Int) for Math { tail add_one(x: Int) { x +% self.delta } }
fn work[m: Math](v: Int) -> Int { m.add_one(v) +% m.add_one(v +% 1) }
fn main() -> Int { with m = Adder(10) { work[m](5) } }

//> outcome: value 31
//> trace:
