// corpus.md §5.W.28 A-foreign-handles ✅ W-Root clause 6: a model keeps its simulation where C keeps its state, behind the handle its op returns: a `File` is libc's `FILE *` natively and a box the model allocates under the interpreter, linear either way, so every path closes it

// `tmpfile`, `fputs`, `ftell` and `fclose` through `Stdio`: the linked handler makes only `Lib` handles and the model only `Sim` ones, each answering the other's as a closed file would. The root installs each handler over its own `Alloc` (W-Root clause 6), and `main` is checked under one signature for both: its row holds `Alloc` and `block`.

//~ OUTCOME value 1200
struct Pos: forget { n: i64 }
enum File: linear { Lib(Ptr[foreign] u8), Sim(Box[heap] Pos) }
effect Stdio {
    tail op tmp() -> Option<File>;
    tail op puts(f: &mut File, s: Str) -> i32;
    tail op tell(f: &File) -> i64;
    tail op close(f: File) -> i32;
}
extern "C" fn c_tmpfile() -> Option<Ptr[foreign] u8> with { block } link "tmpfile";
extern "C" fn c_fputs(s: Str, f: Ptr[foreign] u8) -> i32 with { block } link "fputs";
extern "C" fn c_ftell(f: Ptr[foreign] u8) -> i64 with { block } link "ftell";
extern "C" fn c_fclose(f: Ptr[foreign] u8) -> i32 with { block } link "fclose";

handler StdioLib[a: Alloc[heap]] for Stdio link {
    tail tmp() {
        match c_tmpfile() {
            Some(p) => Some<File>(Lib(p)),
            None => None<File>(),
        }
    }
    tail puts(f: &mut File, s: Str) {
        match &mut *f { Lib(p) => c_fputs(s, *p), Sim(_) => 0i32 -% 1i32 }
    }
    tail tell(f: &File) {
        match &*f { Lib(p) => c_ftell(*p), Sim(_) => 0i64 -% 1i64 }
    }
    tail close(f: File) {
        match f {
            Lib(p) => c_fclose(p),
            Sim(b) => { destroy b; 0i32 -% 1i32 }
        }
    }
}

handler StdioSim[a: Alloc[heap]] for Stdio model {
    tail tmp() { Some<File>(Sim(new[a] Pos { n: 0i64 })) }
    tail puts(f: &mut File, s: Str) {
        match &mut *f {
            Lib(_) => 0i32 -% 1i32,
            Sim(b) => {
                b.n = b.n +% from<u32, i64>(wrap<usize, u32>(str_len(s)));
                1i32
            }
        }
    }
    tail tell(f: &File) {
        match &*f { Lib(_) => 0i64 -% 1i64, Sim(b) => b.n }
    }
    tail close(f: File) {
        match f {
            Lib(_) => 0i32 -% 1i32,
            Sim(b) => { destroy b; 0i32 }
        }
    }
}

fn main[io: Stdio]() -> Int {
    match io.tmp() {
        Some(f) => {
            let w = io.puts(&mut f, "hello, ");
            let v = io.puts(&mut f, "world");
            let at = io.tell(&f);
            let shut = io.close(f);
            from<i64, Int>(at) *% 100 +% from<i32, Int>(shut)
        },
        None => 0,
    }
}
//| struct Pos: forget {
//|     n: i64,
//| }
//|
//| enum File: linear {
//|     Lib(Ptr<u8> in foreign),
//|     Sim(Box<Pos> in heap),
//| }
//|
//| effect Stdio {
//|     fn tmp() -> Option<File>;
//|     fn puts(f: &mut File, s: Str) -> i32;
//|     fn tell(f: &File) -> i64;
//|     fn close(f: File) -> i32;
//| }
//|
//| extern "C" fn c_tmpfile() -> Option<Ptr<u8> in foreign> with {block} link "tmpfile";
//|
//| extern "C" fn c_fputs(s: Str, f: Ptr<u8> in foreign) -> i32 with {block} link "fputs";
//|
//| extern "C" fn c_ftell(f: Ptr<u8> in foreign) -> i64 with {block} link "ftell";
//|
//| extern "C" fn c_fclose(f: Ptr<u8> in foreign) -> i32 with {block} link "fclose";
//|
//| handler StdioLib: link for Stdio with Alloc in heap {
//|     fn tmp() {
//|         match c_tmpfile() {
//|             Some(p) => Some(Lib(p)),
//|             None => None,
//|         }
//|     }
//|     fn puts(f: &mut File, s: Str) {
//|         match f {
//|             Lib(p) => c_fputs(s, *p),
//|             Sim(_) => -1i32,
//|         }
//|     }
//|     fn tell(f: &File) {
//|         match f {
//|             Lib(p) => c_ftell(*p),
//|             Sim(_) => -1i64,
//|         }
//|     }
//|     fn close(f: File) {
//|         match f {
//|             Lib(p) => c_fclose(p),
//|             Sim(_) => -1i32,
//|         }
//|     }
//| }
//|
//| handler StdioSim: model for Stdio with Alloc in heap {
//|     fn tmp() {
//|         Some(Sim(new Pos { n: 0i64 }))
//|     }
//|     fn puts(f: &mut File, s: Str) {
//|         match f {
//|             Lib(_) => -1i32,
//|             Sim(b) => {
//|                 b.n = b.n +% s.len().wrap::<i64>();
//|                 1i32
//|             },
//|         }
//|     }
//|     fn tell(f: &File) {
//|         match f {
//|             Lib(_) => -1i64,
//|             Sim(b) => b.n,
//|         }
//|     }
//|     fn close(f: File) {
//|         match f {
//|             Lib(_) => -1i32,
//|             Sim(_) => 0i32,
//|         }
//|     }
//| }
//|
//| fn main() -> Int with Stdio {
//|     match tmp() {
//|         Some(f) => {
//|             let w = puts(&mut f, "hello, ");
//|             let v = puts(&mut f, "world");
//|             let at = tell(&f);
//|             let shut = close(f);
//|             Int::from(at) *% 100 +% Int::from(shut)
//|         },
//|         None => 0,
//|     }
//| }
