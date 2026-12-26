// Systems.md §27.8:
// Replaces tests/native.rs `env_listing_and_program_real_backends`.
fn main[e: Env]() -> Int {
        let b: Array[4] u8 = array_repeat(0u8, 4);
        let n = 0;
        let total = 0;
        let first = 0;
        loop {
            match e.var_at(wrap<Int, usize>(n), array_view_mut(&mut b)) {
                Ok(len) => {
                    total = total +% wrap<usize, Int>(len);
                    if n == 0 { first = match byte_get(array_view(&b), 0usize) { Some(x) => from<u8, Int>(x), None => 0 } } else { () };
                    n = n +% 1
                },
                Err(err) => { break }
            }
        };
        let name = match e.program(array_view_mut(&mut b)) { Ok(len) => wrap<usize, Int>(len), Err(err) => 0 -% err };
        n *% 100000000 +% total *% 100000 +% first *% 1000 +% name
    }

//> outcome: value -2
//> trace:
