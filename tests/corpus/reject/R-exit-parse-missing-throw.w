// corpus.md §5.N R-exit-parse-missing-throw ❌ W-Name
// Nearest reject to `A-exit-parse-result`: `parse_num` performs `t.throw(BadDigit(b))` without declaring a `Throw<ParseError>` capability parameter in its bound; Core W has no ambient `throw` (W-Name). Declared, it is admitted even under `within realtime` (`step_rt`): `realtime`'s names are open, and a `Throw` handler's row is held where it is supplied (the root `Throw`'s is `{}`).
//~ ERROR W-Name @7
enum ParseError: forget copy { BadDigit(u8), Overflow }

fn step_unbounded(b: u8) -> u8 {
    if b > 9u8 { t.throw(BadDigit(b)) } else { b }
}

fn step_rt[t: Throw<ParseError>](b: u8) -> u8 within realtime {
    if b > 9u8 { t.throw(BadDigit(b)) } else { b }
}

fn main() -> u8 { step_unbounded(5u8) }
//| fn parse(src: &str) -> Ast with Alloc {                  // ERROR: `throw<ParseError>` missing from the row
//|     if b > 9 { throw(ParseError::BadDigit(b)) }
//| }
