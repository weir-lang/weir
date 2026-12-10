// libc's `close` through a foreign effect (W-Root clause 6): natively the root installs
// `DescLib` around `main`, and every `close(99)` fails; the interpreter's root installs
// `DescSim`, which answers each by `coin()`.
effect Desc { tail op close(fd: i32) -> i32; }
extern "C" fn c_close(fd: i32) -> i32 with { block } link "close";
handler DescLib for Desc link { tail close(fd: i32) { c_close(fd) } }
handler DescSim for Desc model { tail close(fd: i32) { if coin() { 0i32 } else { 0i32 -% 1i32 } } }

fn spin[f: Desc](n: Int) -> Int {
    let s = 0;
    let i = 0;
    loop { if i == n { break } else { () }; s = s +% from<i32, Int>(f.close(99i32)); i = i +% 1 };
    s
}

fn main[f: Desc]() -> Int { spin[f](1000) }
