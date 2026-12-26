// Decision 4135: the root's `Env` reads a snapshot of the arguments and of the environment, as
// bytes; a short buffer gets a prefix and the whole length.
// Replaces tests/native.rs `env_args_and_vars`.
fn main[e: Env, p: Panic]() -> Int {
        let b: Array[4] u8 = array_repeat(0u8, 4);
        let n = 0;
        let total = 0;
        let first = 0;
        loop {
            match e.arg(wrap<Int, usize>(n), array_view_mut(&mut b)) {
                Ok(len) => {
                    total = total +% wrap<usize, Int>(len);
                    if n == 0 { first = match byte_get(array_view(&b), 0usize) { Some(x) => from<u8, Int>(x), None => 0 } } else { () };
                    n = n +% 1
                },
                Err(err) => { break }
            }
        };
        let name: Array[13] u8 = array_repeat(0u8, 13);
        let k = put_str[p](array_view_mut(&mut name), 0usize, "WEIR_TEST_VAR");
        let v = match e.var(array_view(&name), array_view_mut(&mut b)) { Ok(len) => wrap<usize, Int>(len), Err(err) => 0 -% err };
        let bad: Array[1] u8 = array_repeat(0u8, 1);
        let j = put_str[p](array_view_mut(&mut bad), 0usize, "=");
        let w = match e.var(array_view(&bad), array_view_mut(&mut b)) { Ok(len) => 0, Err(err) => err };
        n *% 100000000 +% total *% 1000000 +% first *% 1000 +% v *% 10 +% if w == 22 { 1 } else { 0 }
    }

//> outcome: value -19
//> trace:
