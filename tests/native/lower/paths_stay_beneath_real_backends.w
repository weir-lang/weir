// R-Path clause 2 on the real backends: a symbolic link out of the working directory (to `/`, to
// `..`) fails `EXDEV` (18) whether it is the path's last component or leads to it, and one that
// stays inside resolves (`openat2(RESOLVE_BENEATH)`).
// Replaces tests/native.rs `paths_stay_beneath_real_backends`.
fn opened[sy: Sys](r: Result<Fd, Int>) -> Int {
        match r { Ok(f) => { sys_run[sy](op_close(f)); 0 }, Err(e) => e }
    }
    fn main[sy: Sys, p: Panic]() -> Int {
        let pb: Array[32] u8 = array_repeat(0u8, 32);
        match sys_run[sy](op_cwd()) {
            Ok(d) => {
                let n = put_str[p](array_view_mut(&mut pb), 0usize, "esc/etc/passwd");
                let a = opened[sy](sys_run[sy](op_openat(&d, slice[p](array_view(&pb), 0usize, n), 1, 0o644)));
                let m = put_str[p](array_view_mut(&mut pb), 0usize, "up");
                let b = opened[sy](sys_run[sy](op_openat(&d, slice[p](array_view(&pb), 0usize, m), 32, 0o644)));
                let k = put_str[p](array_view_mut(&mut pb), 0usize, "in/f");
                let c = opened[sy](sys_run[sy](op_openat(&d, slice[p](array_view(&pb), 0usize, k), 1, 0o644)));
                let j = put_str[p](array_view_mut(&mut pb), 0usize, "up/x");
                let e = match sys_run[sy](op_mkdirat(&d, slice[p](array_view(&pb), 0usize, j), 0o755)) { Ok(u) => 0, Err(x) => x };
                sys_run[sy](op_close(d));
                a *% 1000000 +% b *% 10000 +% c *% 100 +% e
            },
            Err(x) => 0 -% x
        }
    }

//> outcome: value 2020202
//> trace:
