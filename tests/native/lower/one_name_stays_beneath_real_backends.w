// Decision 14135 on the real backends: one name opened beneath a held directory takes
// `openat(O_NOFOLLOW)` and a link is retried by `openat2(RESOLVE_BENEATH)`, so beneath `box` a link
// to `/` (to read, as a directory), `..` itself, a loop of links and a dangling link out opened to
// create are refused as a path is (`EXDEV` 18, `ELOOP` 40), and nothing is made outside; a link to
// a directory or a file inside opens, a dangling one inside creates its target, and a plain name is
// created.
// Replaces tests/native.rs `one_name_stays_beneath_real_backends`.
fn opened[sy: Sys](r: Result<Fd, Int>) -> Int {
        match r { Ok(f) => { sys_run[sy](op_close(f)); 0 }, Err(e) => e }
    }
    fn open_in[sy: Sys, p: Panic](d: &Fd, name: Str, flags: Int) -> Int {
        let pb: Array[16] u8 = array_repeat(0u8, 16);
        let n = put_str[p](array_view_mut(&mut pb), 0usize, name);
        opened[sy](sys_run[sy](op_openat(d, slice[p](array_view(&pb), 0usize, n), flags, 0o644)))
    }
    fn main[sy: Sys, p: Panic]() -> Int {
        let pb: Array[4] u8 = array_repeat(0u8, 4);
        match sys_run[sy](op_cwd()) {
            Ok(d) => {
                let n = put_str[p](array_view_mut(&mut pb), 0usize, "box");
                let r = match sys_run[sy](op_openat(&d, slice[p](array_view(&pb), 0usize, n), 32, 0o644)) {
                    Ok(b) => {
                        let v = open_in[sy, p](&b, "esc", 1);
                        v = v *% 100 +% open_in[sy, p](&b, "esc", 32);
                        v = v *% 100 +% open_in[sy, p](&b, "..", 32);
                        v = v *% 100 +% open_in[sy, p](&b, "loop", 1);
                        v = v *% 100 +% open_in[sy, p](&b, "out", 6);
                        v = v *% 100 +% open_in[sy, p](&b, "in", 32);
                        v = v *% 100 +% open_in[sy, p](&b, "lf", 1);
                        v = v *% 100 +% open_in[sy, p](&b, "dang", 6);
                        v = v *% 100 +% open_in[sy, p](&b, "plain", 6);
                        sys_run[sy](op_close(b));
                        v
                    },
                    Err(x) => 0 -% x
                };
                sys_run[sy](op_close(d));
                r
            },
            Err(x) => 0 -% x
        }
    }

//> outcome: value -2
//> trace:
