// Decision 11701: `Env.var_at` indexes the variables the interpreter's `std::env::vars_os` reads,
// skipping an environment entry with no `=` after its first byte. Prints each entry `var_at`
// answers in brackets, then a newline, and answers their count.
fn main[e: Env, o: Stdout, p: Panic]() -> Int {
    let b: Bytes[64] = bytes_new(64);
    let i = 0usize;
    loop {
        match e.var_at(i, &mut b) {
            Ok(n) => {
                o.write("[");
                o.write_bytes(slice[p](&b, 0usize, if n < 64usize { n } else { 64usize }));
                o.write("]")
            },
            Err(x) => break
        };
        i = i +% 1usize
    };
    o.write("\n");
    wrap<usize, Int>(i)
}
