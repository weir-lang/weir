// corpus.md §5.N A-exit-parse-result ✅ design §1.1: a parser over `Throw<ParseError>` returning `Result<Ast, ParseError>`
// `parse_num` parses a base-10 `u8` stream into an `Ast` using `add[p]`/`mul[p]`: on an out-of-range digit it raises `BadDigit(b)` through `t: Throw<ParseError>`, and on `u8` overflow a local `Panic` handler (`OverflowThrows[t]`) turns the arithmetic trap into `t.throw(Overflow)`. `parse` installs `CatchParse<Ast>` to return `Result<Ast, ParseError>`.
//~ OUTCOME value 42
//~ TRACE ok:42, err:overflow, err:digit:99
enum ParseError: forget copy { BadDigit(u8), Overflow }
struct Ast: forget copy { val: u8 }
struct Input: forget copy { d0: u8, d1: u8, d2: u8 }

handler OverflowThrows[t: Throw<ParseError>] for Panic {
    raise panic(m: Str) { t.throw(Overflow) }
}
handler CatchParse<T: linear> for Throw<ParseError> {
    raise throw(e: ParseError) { Err<T, ParseError>(e) }
}

fn step_digit[t: Throw<ParseError>, p: Panic](acc: u8, b: u8) -> u8 {
    if b > 9u8 { t.throw(BadDigit(b)) } else { add[p](mul[p](acc, 10u8), b) }
}

pub fn parse_num[t: Throw<ParseError>](src: &Input) -> Ast {
    let n = with p = OverflowThrows[t] {
        let a0 = step_digit[t, p](0u8, src.d0);
        let a1 = step_digit[t, p](a0, src.d1);
        step_digit[t, p](a1, src.d2)
    };
    Ast { val: n }
}

pub fn parse(src: &Input) -> Result<Ast, ParseError> {
    with t = CatchParse<Ast> {
        Ok<Ast, ParseError>(parse_num[t](src))
    }
}

fn inspect(res: Result<Ast, ParseError>) -> u8 {
    match res {
        Ok(ast) => {
            event("ok:42");
            ast.val
        },
        Err(err) => match err {
            BadDigit(b) => { event("err:digit:99"); b },
            Overflow => { event("err:overflow"); 0u8 },
        },
    }
}

fn main() -> u8 {
    let ok_in = Input { d0: 0u8, d1: 4u8, d2: 2u8 };
    let ov_in = Input { d0: 3u8, d1: 0u8, d2: 0u8 };
    let bd_in = Input { d0: 1u8, d1: 99u8, d2: 0u8 };
    let v1 = inspect(parse(&ok_in));
    let v2 = inspect(parse(&ov_in));
    let v3 = inspect(parse(&bd_in));
    v1 +% v2 +% (v3 -% 99u8)
}
//| fn parse(src: &str) -> Ast with Alloc, Throw<ParseError>
//| fn checksum(buf: &[u8]) -> u32                           // no `with`: cannot allocate, free, block, suspend, or panic
