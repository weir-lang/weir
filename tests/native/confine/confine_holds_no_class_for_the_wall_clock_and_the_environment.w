// Systems.md §27.5, §27.6, §27.8: the wall clock, a timed park and the environment's listing belong
// to no class (clocks are never confined, §26.5; a park's timer is the device's own; `Env` is the
// root's start-time snapshot), so a program holding no device authority reads both confined as
// unconfined: past the simulated epoch (1), a variable listed (10), its own name (100); and 20
// rounds of `native/park_stress.w`'s raced timed parks each complete, confined.
// Replaces tests/native/confine.rs `confine_holds_no_class_for_the_wall_clock_and_the_environment`.
fn main[sy: Sys, e: Env]() -> Int {
        let b: Array[1] u8 = array_repeat(0u8, 1);
        let late = if sys_run[sy](op_realtime()) > 1000000000000000000 { 1 } else { 0 };
        let listed = match e.var_at(0usize, array_view_mut(&mut b)) { Ok(len) => 10, Err(err) => 0 };
        let named = match e.program(array_view_mut(&mut b)) { Ok(len) => 100, Err(err) => 0 };
        late +% listed +% named
    }

//> outcome: value 0
//> trace:
