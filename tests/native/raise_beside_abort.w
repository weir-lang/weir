effect Src {
    fallible op get() -> u8;
    raise op bad(n: usize) -> !;
    raise op worse(n: usize) -> !;
}

handler Reader(n: usize, mut at: &mut usize) for Src {
    fallible get() {
        let i = *self.at;
        if i < self.n {
            *self.at = i +% 1usize;
            1u8
        } else { abort(Err<u8, usize>(i +% 1000usize)) }
    }
    raise bad(n: usize) { Err<u8, usize>(n +% 100usize) }
    raise worse(n: usize) { Err<u8, usize>(n +% 200usize) }
}

effect Step {
    linear op step() -> Unit;
    fallible op get() -> u8;
    raise op bad(n: usize) -> !;
    raise op worse(n: usize) -> !;
}

handler Stepper(n: usize, mut at: &mut usize) for Step {
    linear step() cont k { resume k(()) }
    fallible get() {
        let i = *self.at;
        if i < self.n {
            *self.at = i +% 1usize;
            1u8
        } else { abort(Err<u8, usize>(i +% 1000usize)) }
    }
    raise bad(n: usize) { Err<u8, usize>(n +% 100usize) }
    raise worse(n: usize) { Err<u8, usize>(n +% 200usize) }
}

fn answer(r: Result<u8, usize>) -> Int {
    match r {
        Ok(v) => wrap<u8, Int>(v),
        Err(e) => wrap<usize, Int>(e),
    }
}

// Two reads of `n` bytes, the first then answered by `bad` (1), `worse` (2) or nothing (0).
fn read(n: usize, which: Int) -> Int {
    let at = 0usize;
    answer(with h = Reader(n, &mut at) {
        let x = h.get();
        if which == 1 { h.bad(wrap<u8, usize>(x)) } else if which == 2 { h.worse(wrap<u8, usize>(x)) } else { () };
        let y = h.get();
        Ok<u8, usize>(x +% y)
    })
}

fn read_stepped(n: usize, which: Int) -> Int {
    let at = 0usize;
    answer(with h = Stepper(n, &mut at) {
        let x = h.get();
        h.step();
        if which == 1 { h.bad(wrap<u8, usize>(x)) } else if which == 2 { h.worse(wrap<u8, usize>(x)) } else { () };
        let y = h.get();
        Ok<u8, usize>(x +% y)
    })
}

fn main() -> Int {
    let a = read(1usize, 0) *% 1000000000 +% read(2usize, 0) *% 1000000 +% read(1usize, 1) *% 1000 +% read(1usize, 2);
    let b = read_stepped(1usize, 0) *% 1000000000 +% read_stepped(2usize, 0) *% 1000000 +% read_stepped(1usize, 1) *% 1000 +% read_stepped(1usize, 2);
    a *% 10 +% b
}
