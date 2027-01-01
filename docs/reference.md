# The Weir reference

The surface language (`.weir` files) as of 0.1.0, construct by construct: its grammar, what it means, and a program that shows it. Every program here is complete and was run; the `//> ` lines that close it are what `weir run` prints for it (`outcome:` is what `main` returned, `trace:` the `event(…)` messages in order). To learn the language in order, read docs/tutorial.md. For the exact translation of each form into the checker's core language, read docs/surface.md.

**Grammar notation.** `"word"` is literal text, `[ x ]` is optional, `x*` repeats, `x,*` is a list separated by commas (a trailing comma is allowed), `|` separates alternatives and `(* … *)` is a comment. `name` is an identifier, `Name` one that starts with an uppercase letter and `NAME` one in capitals (§1.2). Each nonterminal is defined in the section of its construct: `ty` and `region` in §2, `expr` and `block` in §3, `stmt` and `pattern` in §4, `row` in §5.4, `tparams`, `targs` and `bound` in §5.9, `kind` and `cattr` in §6.

## 1. Lexical structure

### 1.1 Comments

```ebnf
comment = "//" (* to the end of the line *) | "/*" (* text and nested comments *) "*/" ;
doc     = "///" (* documents the item, field, variant, operation or method after it *)
        | "//!" (* before the first item: documents the file's module *) ;
```

Comments are ignored by everything but `weir fmt`, which keeps them, `weir doc`, which reads doc comments as Markdown, and `weir test`, which runs each ` ```weir ` block of a doc comment as a program of its own: a whole program, with its own `use` lines and `fn main`, whose closing `//> ` lines are what `weir run` prints for it (` ```weir no_run ` is only checked, ` ```weir error R-Loan ` must be refused by that rule; surface.md §15). Block comments nest, so code that already holds one can be commented out.

```weir
//! A module comment.

/// Doubles `x`.
fn double(x: Int) -> Int with Panic {
    x * 2 // a line comment
}

fn main() -> Int with Panic {
    /* a block comment /* with one inside */ still a comment */
    double(21)
}

//> outcome: value 42
//> trace:
```

### 1.2 Identifiers and the reserved `__`

```ebnf
name = ( letter | "_" ) ( letter | digit | "_" )* ;    (* ASCII; `_` alone is the wildcard *)
Name = (* a name whose first letter is uppercase *) ;
NAME = (* a name in capitals: a `const`, by convention *) ;
```

The case of the first letter decides what a name is. Types, effects, handlers, traits, enum variants and type parameters start with an uppercase letter; functions, locals, fields, modules and region parameters start with a lowercase letter or `_`. In a pattern an uppercase name is a variant and a lowercase one binds. No identifier may contain two underscores in a row, because Weir keeps `__` for the names it generates: `let a__b = 1;` is ``S-Name: identifier `a__b` may not contain `__` ``.

### 1.3 Keywords

No word is reserved by the lexer: the parser recognises each word below where its construct can start, and elsewhere it is an identifier (the program below runs). A word of the first group that starts an expression by itself (`new`, `destroy`, `forget`, `discard`, `cancel`, `resume`, `return`, `break`, `continue`, `if`, `match`, `loop`, `while`, `for`, `with`, `unsafe`, `wrapping`, `shield`) names no local, parameter or private function: the use would be read as its construct, so the declaration is ``error[S-Parse]``. A method may have the name (`T::new(…)`, `x.destroy()`), and so may a `pub` function, called by its module's path (`task::new(…)`).

| group | words |
|---|---|
| start an expression or statement | `break` `cancel` `continue` `destroy` `discard` `false` `for` `forget` `if` `let` `loop` `match` `move` `new` `resume` `return` `shield` `true` `unsafe` `while` `with` `within` `wrapping`; also `comptime` before `for` or `match`, `par` before a capability list and `dyn` before a closure |
| reserved names | `self` (a method's receiver, a handler's state), `Self` (the type of an `impl` or trait), `abort` and `event` (built-in forms written as calls), `_` |
| declarations | `const` `effect` `enum` `export` `extern` `fn` `handler` `impl` `limit` `pub` `row` `static` `struct` `trait` `type` `use` |
| inside declarations | `cont` `default` `drop` `else` `ensures` `finally` `from` `in` `invariant` `link` `mut` `on_abort` `out` `requires` `reserve` `where` |
| attributes (§5.10) | `test` `builtin` `on_abort` `inline` `always` `never` |
| control kinds (§6.2) | `tail` `fallible` `raise` `terminal` `linear` `once` |
| type attributes and bounds (§5.2, §5.9) | `copy` `forget` `destruct` `linear` `fix` `affine` `align` `owned` `portable` `drops` `reflect` |
| handler and capability attributes (§6.6) | `shared` `strict` `cross` `link` `model` `portable` `any` `migrates` `local` `quiet` `unpinned` `movable` `terminates` `inside` `captures` `held` `keep` `row` |
| limits (§6.7) | `names` `any` `only` `except` `ground` `edges` |
| region names (§7) | `heap` `home` `caller` |

The names of the built-in types every program is written with cannot name a declaration of yours: `Int`, `Bool`, `Str`, `char`, `Box`, `Simd`, `Mask` and the number types. A `struct` or `enum` may take any other built-in type's name (`Mutex`, `Pool`, `Queue`, `Unit`, §9.1) and hides it in its module and where it is imported, as in Rust. `Slice` and `Bytes` are free, except for a type parameter or an associated type: `[T]` and `[u8]` are how those types are written. A function of yours may have the name of a built-in function (§10).

```weir
fn main() -> Int {
    let linear = 1;
    let handler = 2;
    let once = 3;
    linear +% handler +% once
}

//> outcome: value 6
//> trace:
```

### 1.4 Integer, byte and character literals

```ebnf
int     = ( digits | "0x" hex | "0b" bin | "0o" oct ) [ isuffix ] ;    (* `_` may separate digits *)
isuffix = "i8" | "i16" | "i32" | "i64" | "isize" | "u8" | "u16" | "u32" | "u64" | "usize" ;
byte    = "b'" ( (* one printable ASCII character but ' and \ *) | escape ) "'" ;
escape  = "\n" | "\r" | "\t" | "\0" | "\\" | "\'" | "\"" | "\x" hex hex ;
char    = "'" ( (* one character but ', \ and a newline *) | escape | "\u{" hex+ "}" ) "'" ;   (* \xHH up to 7F *)
```

A literal without a suffix takes the integer type its context expects (the other operand's, a parameter's, an annotation's) and is an `Int` when nothing says. An operand takes the other operand's type on either side of the operator: with `seed: u64`, `(14695981039346656037 ^ seed) *% 1099511628211` is a `u64`, its first literal too, though that literal is past `Int`'s range. The prefixes are lowercase. `-` before a literal is part of the constant, so `-128i8` is the smallest `i8`; a literal outside the range of the type it takes is an error (`300 + b` with `b: u8`, or `14695981039346656037` where nothing gives it a type wider than `Int`). A byte literal `b'a'` is the integer 97: the integer type its context expects, and a `u8` when nothing says, as in Rust. A character literal `'a'` is a `char` (§2.1): one character of the source, `é` and `😀` included, or an escape naming one, `\u{…}` with one to six hex digits. A literal that names no character (`''`, `'ab'`, `'\q'`, `'\x80'`, the surrogate `'\u{D800}'`, `'\u{110000}'`) is `S-Parse` saying why.

```weir
fn main() -> Int with Panic {
    let million = 1_000_000;
    let mask = 0xFF;
    let bits = 0b1010;
    let mode = 0o17;
    let small = 7u8;
    let least = -128i8;
    let letter: u8 = b'a';
    let grin = '😀';
    let chars = Int::from(grin) - Int::from('\u{20AC}');
    million + mask + bits + mode + Int::from(small) + Int::from(least) + Int::from(letter) + chars
}

//> outcome: value 1120404
//> trace:
```

### 1.5 Float literals

```ebnf
float    = digits "." digits [ exponent ] [ fsuffix ] | digits exponent [ fsuffix ] | digits fsuffix ;
exponent = "e" [ "-" ] digits ;
fsuffix  = "f32" | "f64" ;
```

A float literal has a fraction, an exponent or a float suffix. Without a suffix it takes the float type expected and is an `f64` when nothing says. `1.` is not a float: it is the integer `1` followed by a `.`, which is why `2.0.sqrt()` is a method call. An integer literal is never a float: write `1.0`.

```weir
fn main() -> f64 {
    let half = 0.5;
    let kilo = 1e3;
    let milli = 2.5e-3;
    let single = 1.5f32;
    half + kilo + milli + f64::from(single) + 16.0.sqrt()
}

//> outcome: value 1006.0025
//> trace:
```

### 1.6 Strings, byte strings and `f"…"`

```ebnf
string  = '"' ( (* any character but " and \, newline included *) | escape | "\u{" hex+ "}" )* '"' ;    (* \xHH up to 7F *)
bstring = 'b"' ( (* printable ASCII but " and \, newline included *) | escape )* '"' ;  (* \xHH up to FF *)
fstring = 'f"' ( (* string text *) | "{{" | "}}" | "{" expr [ ":" spec ] "}" )* '"' ;    (* one line *)
spec    = [ [ fill ] ( "<" | "^" | ">" ) ] [ "+" ] [ "#" ] [ "0" ] [ int ] [ "." int ] [ "?" | "x" | "X" | "b" | "o" | "e" | "E" ] ;
```

A string literal is a `Str`: immutable UTF-8 text that lives for the whole program, so it is `copy` and borrows nothing. It may span lines, as Rust's may: each newline in it is part of its text, and so is the indentation of the lines after the first. A byte string `b"…"` is a `&[u8]` of exactly the bytes written; it may span lines too, each newline the byte `\n`, and `weir fmt` keeps it as written, since its lines are its bytes. In a file with CRLF line ends a CR just before a newline inside either literal is no part of it, as rustc reads CRLF as LF, so a literal's text does not depend on how the file's lines end; any other CR is a character of a string literal and an error in a byte string. Where an array is expected, a byte string is one, as in Rust: `b"ab\0"` for a `&[u8; 3]` and `*b"WEIR"` for a `[u8; 4]`. An interpolated literal `f"…{e}…"`, also one line, is its text as a borrowed `Display` value, as Rust's `format_args!` is: each `{e}` is evaluated where the literal is written, once, and borrowed, and the text is written only when a sink formats the value, each hole by its type's `Display` impl, so `println(f"{n} items")`, `s.push_fmt(f"…")`, `out.write_fmt(f"…")` and `info(f"…")` allocate nothing for it and need no `Alloc` (`std::string`'s `Fmt`, §12). A hole of reference type `&T` (or `&mut T`, or `&&T`) is written as its `T`, as Rust's `Display for &T` forwards, so `for e in &buf { println(f"{e}") }` prints each element (a `&[u8]` is `Display` itself, its bytes as text), and `{{` and `}}` are literal braces. The value borrows its holes to the end of the enclosing block: bound once, `let m = f"…";`, it may be formatted by several sinks, each writing the same text, while a write to a hole's place before its last use is an error (R-Loan) and so is the value leaving the block of a hole's local (R-Escape). `String::from_fmt(f"…")` keeps the text as an owned `String` in the region of the `Alloc` in scope (Rust's `format!`), which is what a `String` result, a field or `event` takes; an `f"…"` where a `String` is expected is an error naming that call. `&f"…"` is an ordinary borrow of the value, which no sink takes, since no `&T` is `Display`. A hole may end in a format specification, Rust's `format_spec` with Rust's meaning: `{x:?}` writes `x`'s `Debug` text (`std::debug`), `{n:04}` and `{n:+}` a sign and zeros, `{b:02x}`, `{b:#X}`, `{b:08b}`, `{b:o}` a radix, `{s:>12}`, `{s:*^9}`, `{s:<6}` a fill and an alignment, `{r:.3}` a precision (a float's fraction digits, rounded half to even; a text cut to that many `char`s), `{r:e}` and `{r:.2E}` an exponent. A width counts `char`s, not display columns, as Rust's does. The spec starts at the hole's last `:` outside its expression's brackets that is not part of `::` and is followed by a whole spec up to the `}`, so `{a::b}`, `{m[k]:>4}` and `{S { f: 1 }:?}` read as written. A radix needs `FmtInt` of the hole's type (every integer has it; a `Str` or a float has not, as in Rust), `?` needs `Debug`: a type without it is an error at the hole. Not taken, each an error naming what to write: `#?`, a width or precision from an argument (`{x:w$}`, `{x:.*}`), `x?`. A width known only at run time is `String::push_padded`'s, a precision `push_fixed`'s.

```weir
use std::string::{String, println};

fn main() -> usize with Alloc, Stdout, Panic {
    let euro = "\u{20AC}";
    let tab = "a\tb\x41";
    let bytes = b"GET \xff";
    let n = 3;
    let line = f"{n} items, {n * 2} halves, {{braces}}";
    println(line);
    let kept = String::from_fmt(f"[{n:03}] [{255u8:#x}] [{"ab":>4}] [{2.0 / 3.0:.3}] [{"é":?}]");
    kept.println();
    euro.len() + tab.len() + bytes.len()
}

//> 3 items, 6 halves, {braces}
//> [003] [0xff] [  ab] [0.667] ["é"]
//> outcome: value 12
//> trace:
```

## 2. Types

```ebnf
ty     = scalar | tuple | array | view | reference | pointer | fn_ty | boxed_fn
       | Name [ targs ] [ "in" region ]            (* a struct, an enum or a type parameter *)
       | ( Name | "Self" ) "::" Name               (* an associated type, §5.8 *)
       | "Self" | "(" ty ")" ;
scalar = "Int" | "Bool" | "char" | "Unit" | "()" | "Str" | "!" | isuffix | fsuffix ;
region = name | "heap" | "home" | "caller" | "_" ;    (* §7 *)
```

### 2.1 Scalars

`Int` is a signed 64-bit integer, the type of an unsuffixed literal. The fixed-width integers are `i8` `i16` `i32` `i64` `isize` and `u8` `u16` `u32` `u64` `usize`; indexes and lengths are `usize`. `f32` and `f64` are IEEE 754 floats. `Bool` is `true` or `false`, `Unit` (also written `()`) has the one value `()`, `Str` is a string literal's type, and `!` is the type of an expression that never produces a value (`return`, `break`, a `raise` operation). Integer types never convert implicitly (§3.5). Each integer type has the constants `T::MIN`, `T::MAX` and `T::BITS`.

`char` is a Unicode scalar value, as Rust's: a code point in `0..=0x10FFFF` other than a surrogate (`0xD800..=0xDFFF`), four bytes, `copy`. Every `char` is valid wherever it came from (a literal, a conversion that tested it, §3.5), so no code downstream checks again. `==` and the order operators compare scalar values, which is the order of UTF-8 text's bytes; there is no arithmetic on a `char` (`'a' + 1` is an error): compute on `u32::from(c)` and come back through `char::from_u32`. Its methods, Rust's names, need no `use` (`std::char`, §12): `c.to_digit(radix)` and `char::from_digit(d, radix)`, `c.len_utf8()`, `c.encode_utf8(&mut buf[..])` (the length written, 0 when `buf` is short), the ASCII family `is_ascii`, `is_ascii_digit`, `is_ascii_hexdigit`, `is_ascii_alphabetic`, `is_ascii_alphanumeric`, `is_ascii_uppercase`, `is_ascii_lowercase`, `is_ascii_whitespace`, `is_ascii_punctuation`, `is_ascii_graphic`, `is_ascii_control`, `to_ascii_lowercase`, `to_ascii_uppercase`, `eq_ignore_ascii_case`, and the Unicode ones `is_alphabetic`, `is_whitespace`, `is_numeric`, `is_alphanumeric`, `is_lowercase`, `is_uppercase`, `to_lowercase` and `to_uppercase` (`std::unicode`'s answers: `'é'.is_alphabetic()`, and `for c in 'ß'.to_uppercase() { … }` pulls `S`, `S`). A `Str`'s characters are `s.chars()`, and with each one's byte offset `s.char_indices()` (`std::str`): `for c in "héllo😀".chars() { … }`.

```weir
fn main() -> Int {
    let big: u64 = u64::MAX;
    let narrow: i16 = i16::MIN;
    let yes: Bool = big > 0 && narrow < 0;
    let nothing: Unit = ();
    let name: Str = "weir";
    let initial: char = 'w';
    if yes && initial < 'x' && name.len() == 4 && nothing == () { Int::from(u8::BITS) +% Int::from(narrow) } else { 0 }
}

//> outcome: value -32760
//> trace:
```

The integer types' methods beyond the built-in ones of §10 are `std::num`'s, and the floats' are `std::math`'s (§12); like `char`'s they need no `use`, and they take Rust's names. Every integer type and `Int` has `pow`, `div_euclid` and `rem_euclid` (never negative), `abs_diff`, `min`, `max`, `clamp`, `isqrt`, `ilog2`, `ilog10`, `midpoint` and the rest of Rust's set (`abs` and `signum` on the signed ones, `div_ceil` and `next_power_of_two` on the unsigned), each with its `checked_` form (`None` where Rust's is, performing nothing) and, for powers, `saturating_` and `wrapping_` forms. A trapping form traps where Rust's panics, through the operator that overflows, so it needs `Panic` in the row as `*` does. The floats have the constants `f64::PI`, `TAU`, `E`, `LN_2`, `SQRT_2`, `INFINITY`, `NAN`, `EPSILON`, `MAX`, `MIN_POSITIVE` and their kin, and `sin`, `cos`, `tan`, their inverses, `atan2`, `sinh`, `cosh`, `tanh`, `exp`, `exp2`, `exp_m1`, `ln`, `log2`, `log10`, `ln_1p`, `powf`, `powi`, `hypot`, `cbrt` and the small ones (`fract`, `signum`, `copysign`, `clamp`, `to_degrees`, …). They are written in Weir, ported from musl's C, never the platform's libm, so `weir run` and every native target give the same bits; each is within its source's error, about 1 ULP and 2.2 at worst, not correctly rounded.

```weir
fn main() -> Int with Panic {
    let wrapped = (-7).rem_euclid(3);
    let power = 3.pow(4);
    let none = i8::MIN.checked_abs().is_none();
    let root = Int::from(1000u32.isqrt());
    let angle = (f64::PI / 6.0).sin();
    let rounded = (angle * 100.0).round().sat::<Int>();
    if none { wrapped + power + root + rounded } else { 0 }
}

//> outcome: value 164
//> trace:
```

### 2.2 Tuples

```ebnf
tuple = "(" ty "," ty,* ")" ;    (* 2 to 6 components *)
```

A tuple groups two to six values; `t.0`, `t.1`, … are its fields and `let (a, b) = t;` takes it apart. It is `copy` when all its components are. There is no one-element tuple: `(T)` is `T`.

```weir
fn div_rem(a: Int, b: Int) -> (Int, Int) with Panic {
    (a / b, a % b)
}

fn main() -> Int with Panic {
    let t = div_rem(17, 5);
    let (q, r) = t;
    q * 10 + r + t.0
}

//> outcome: value 35
//> trace:
```

### 2.3 Arrays, byte views and slices

```ebnf
array = "[" ty ";" ( int | NAME | expr ) "]" ;    (* the length: a literal, a `usize` const, or a constant written in place *)
view  = "[" ty "]" ;                       (* only behind `&` or `&mut` *)
```

`[T; N]` is `N` values of `T` stored inline, with no allocation; `[x; N]` repeats a `copy` value and `[a, b, c]` lists the elements. The elements have one type: an unsuffixed integer literal among them takes the type of the others, as an operand takes the other operand's (§1.4), so `[b'+', id, 0, 0]` with `id: u8` is a `[u8; 4]`, and so is `[b'?', 0, 0, 0]` (a byte literal is a `u8` where nothing else says), while `[0, 1]`, with nothing to say, is an `[Int; 2]`; a literal out of the type it takes (`[id, 300]`) and elements of two types (`[id, 1u16]`) are errors. `[]` is the empty array of any `T`, a type parameter or a type that is not `copy` included: `let none: [i32; 0] = [];`, `f(&[])` at an `&[String]`. `T` comes from the type expected there or from a later use, as any inferred type does, and an `[]` nothing gives a type is `S-Type`. An array is `copy` when `T` is, `[u8; N]` included: passing or assigning it copies all `N` elements, so pass `&a` where no copy is meant. `&[T]` and `&mut [T]` are views of consecutive elements owned elsewhere: of an array, of a `Buf<T>` (std's growable buffer), or of part of either, written `&a[lo..hi]`. `[u8; N]` and `&[u8]` are the byte forms every I/O operation takes; a byte string literal is a `&[u8]`. `a.len()` is the length; indexing is §3.7.

A length is a literal, a `usize` `const`, or a constant expression written in place, as Rust's: `[u64; (PAGE - 16) / 16]`, `[0u64; PAGE / size_of::<Slot>()]`. `size_of::<T>()` and `align_of::<T>()` are `T`'s size and alignment in bytes as `usize`s, padding and `align(N)` included, the layout native code lays it out by: a struct's fields in their declared order at C's offsets, an enum as Rust's `#[repr(C, u8)]` (its tag the smallest unsigned integer that numbers the variants, none for one variant, then each variant's fields as a C struct, so a field-less enum is 1 byte, `Option<u8>` 2 and `Option<u64>` 16), except that a field-less variant beside one holding only a borrow or a `Box` is that pointer, null (`Option<&T>` and `Option<Box<T>>` are 8). In a `const` or a length they are numbers the compiler knows, so a node can be sized from its fields' types and a page (`const CAP: usize = (4096 - size_of::<Header>()) / size_of::<Slot>();`). A length written in place is read where the module's items are: it may name `const`s and types, not a local, `Self` or a type parameter, so a length cannot yet depend on a type parameter's size (write one `const` per concrete type).

```weir
fn total(xs: &[Int]) -> Int {
    let t = 0;
    for x in xs {
        t +%= *x;
    }
    t
}

fn main() -> Int {
    let a: [Int; 4] = [1, 2, 3, 4];
    let zeros = [0u8; 16];
    total(&a[..]) +% total(&a[1..3]) +% zeros.len().wrap::<Int>()
}

//> outcome: value 31
//> trace:
```

### 2.4 References

```ebnf
reference = "&" [ origins ] [ "mut" ] ty ;
origins   = "{" place,* "}" ;              (* in a result type: what it borrows, `self`, a parameter or a field path of one *)
```

`&T` is a shared borrow and `&mut T` an exclusive one, as in Rust, but with no lifetime parameters to write. A reference cannot outlive what it borrows, and `&` and `&mut` exclude each other both ways (rule R-Loan): an `&mut` or a write of a place ends the borrows of it taken before, a shared borrow of a place ends a live `&mut` of it unless it is taken through that `&mut` (`&*m`, `&m.f`), and a call ends what its footprint writes through its `&mut` operands. An `&mut` is a `copy` value, and copying it out of a place `m` (into a `let`, a struct, a closure, a call's argument, a return) is the reborrow `&mut *m`, as Rust's implicit reborrow: `m` stays usable, and a later write through `m` ends the copy and what was borrowed through it (`let b = m; *m = 2; *b` is R-Loan), as does a copy of a `copy` struct holding an `&mut` (design decision 86). So an `&mut` used again inside a later argument of a call that takes it, `put(b, put(b, 1))`, is R-Loan: bind the inner call with `let` first (docs/idioms.md §12). Every `&mut` argument of a call is two-phase, not only a method's receiver: it starts at the call, after the later arguments, so `g(&mut n, f(&n))` reads `n` first. Reading a local or a field by value takes no borrow, so it is allowed beside a live `&mut` of it; an index `a[i]` or a method taking `&self` borrows. A method call borrows its receiver with no `&` written, so an R-Loan report names that borrow by the call as written and points at the call: `let v = table.get(&key); table.insert("b", 2); v` is ``error[R-Loan]: `v` holds the shared loan of `table` that `table.get(&key)` takes, ended by the call `table.insert("b", 2)`, which writes through the receiver `table` `` at the use of `v`, with notes at both calls, and an indexed receiver is named as written too (`` the `&mut` borrow of `s[i]` that `s[i].set(3)` takes ``). `*r` reads or writes through a reference; a field access or method call goes through any number of references by itself. Locals are mutable without `mut`: the word appears only in `&mut` and on handler state (§6.3). A shared borrow of a constant, a value the program's text fixes, is of the one copy the program keeps and lasts as long as the program [from Rust: rvalue static promotion]: `&TABLE` of a `const`, a field, an element or a range of one, `&[1, 2, 3]`, `&[]`, `&-1`, `None => &0`. So a function returns it and a struct keeps it with no lifetime to name, where the type owns nothing: `&None` of an `Option<Box<T>>` or of a type not known yet there (`let r = &None;`), `&[x]` of a local `x`, an `&mut` and an `&[0; N]` past 65536 elements or with a `const` for `N` are not. A borrow or a dereference of any other value that has no name is of a temporary that lives to the end of the enclosing block: `f(&Minus)`, `f(&Number(5))`, `*x.unwrap_or(&0)` and `first(&v).len` are accepted, and a borrow of such a temporary that would outlive the block is R-Escape. One limit as of 0.1.0: once a call of the same statement comes before it, only a literal, a `const` or a variant without fields is given a temporary (`f(g(), &0)` is accepted; `f(g(), &h())` and `g() + *h()` are W-Type "only places can be borrowed" or "dereferenced"), so bind the value with `let` first. Nor is such a value evaluated ahead of a read of a local it writes: `g(n, &bump(&mut n))` would hand `g` the `n` that `bump` wrote, so it is ``S-Type: this call writes `n`, which the statement read before it; bind the call with `let` first``, while `g(n, &bump(&mut m))` and `f(&bump(&mut n), n)` are accepted.

```weir
fn bump(n: &mut Int) {
    *n +%= 1;
}

fn read(n: &Int) -> Int {
    *n
}

fn main() -> Int {
    let n = 40;
    bump(&mut n);
    bump(&mut n);
    read(&n)
}

//> outcome: value 42
//> trace:
```

**What a result borrows.** A function that answers a borrow and takes several says which of them it comes from by an *origin*, `-> &{b} [u8]`; with none, and no `self`, the result counts as a borrow of every borrowed argument, and each must outlive it. The form goes wherever the reference stands in the result, `Option<&{b} [u8]>`, once for all the parts of a tuple. Below, `after` may answer a part of `text` found with a `mark` that ends first; with a plain `&[u8]` the `return` in `rest` is ``error[R-Escape]``.

```weir
use std::buf::{Buf};

fn after(text: &[u8], mark: &[u8]) -> Option<&{text} [u8]> {
    if text.starts_with(mark) { text.get_range(mark.len(), text.len()) } else { None }
}

fn rest(line: &[u8], indent: usize) -> &[u8] with Alloc {
    let mark: Buf<u8> = Buf::new();
    mark.resize(indent, b' ');
    after(line, &mark) ?? line
}

fn main() -> usize with Alloc {
    rest(b"  ab", 2).len()
}

//> outcome: value 2
//> trace:
```

### 2.5 `Box<T>`, `Rc<T>` and `Arc<T>`

```ebnf
pointer = ( "Box" | "Rc" | "Arc" ) "<" ty ">" [ "in" region ] ;
```

A `Box<T>` owns one `T` allocated in a region (§7): `new` or `Box::new(v)` makes one through the `Alloc` in scope, and it is freed where its owner's scope ends, or by `Box::into_inner(b)`, which takes the box by value, frees it, and answers the `T` it held (its destructor not run). `Box<T> in r` names the region; without `in`, the box is in the caller's region, or, in a struct field, in the region the struct itself is in. `Rc<T>` (`rc(v)`, `rc_clone(&x)`) is a reference-counted pointer for one thread, and `Arc<T>` (`arc(v)`, `arc_clone(&x)`) its atomically counted, read-only form that threads may share. `*p` and `p.field` read through all three. `*` applies to a place, not to a call's result: bind `f()` with `let` first.

```weir
struct Node {
    value: Int,
    next: Option<Box<Node>>,
}

fn main() -> Int with Alloc {
    let tail = Box::new(Node { value: 2, next: None });
    let head = new Node { value: 1, next: Some(tail) };
    let shared: Rc<Int> = rc(10);
    let again = rc_clone(&shared);
    let atomic: Arc<Int> = arc(100);
    let second = match &head.next {
        Some(n) => n.value,
        None => 0,
    };
    head.value +% second +% *shared +% *again +% *atomic
}

//> outcome: value 123
//> trace:
```

`replace(&mut place, v)` stores `v` in a place and answers what it held, and `swap(&mut a, &mut b)` exchanges the values of two places (Rust's `mem::swap`); neither runs a destructor. Where the old value is not wanted, `place = v` drops it. `replace`'s first operand and each of `swap`'s, in either position, is `&mut` of a place (a variable, a field, `*b` through a box or a borrow, an element `v[i]` of an array, a slice or a `Buf`) or an `&mut` variable: another expression answering an `&mut` (`v.get_mut(i)`, a call) is bound with `let` first. `swap`'s two places hold one sized type, so two slices `a, b: &mut [u8]` are swapped as the views, `swap(&mut a, &mut b)`, never as their contents (`swap(a, b)` is rejected), and they are distinct places: `swap(&mut v[i], &mut v[j])` of a slice or a `Buf` checks only where the facts keep `i` and `j` apart (after `if i == j { return }`), of an array never (an element's borrow lends the whole array), and `v.swap(i, j)` exchanges two elements of one slice, array or `Buf` in place.

An `Rc`'s payload, like a `Ref`'s or a `Gen`'s (§7), is shared by every copy of the handle, and each copy may write it in place: `h.count = e` through any `&Rc<Hit>`, or a built-in that writes an operand (`replace(&mut h.count, e)`). Below such a shared path there is no exclusivity, as Rust has none below an `&&mut T` or in a `Cell`: an `&mut` the payload holds is a shared borrow there, readable but never written through (rule W-Type). So four things are rejected, each with its rewrite:

- **Writing through an `&mut` held in a handle**, `*held.total = 41`, or in a `shared` handler's state, `*self.m = 5`: keep the value itself in the payload and write it in place (`Hit { count }`, not `Holder { total: &mut n }`), or write through an `&mut` kept outside the handle. A handler that writes through an `&mut` field drops `shared`: an exclusive receiver's state is its own.
- **Copying such an `&mut` out**, `let m = held.total` (by a field read, `*`, `array_get` or `gen_get`), or a struct holding one in its own fields, a `Box` or another `&mut`: reborrow it as `&*held.total`, which reads. A value whose `&mut` sits behind an `&`, a handle or a `Mutex` (an `&Rc<Holder>`, a `Ref`) copies out freely.
- **Making an `&mut` into a handle's storage**, `bump(&mut again.count)` or `match &mut r.next`, and `&mut self.m` of a field holding an `&mut` in a `shared` clause: hand the callee the handle (`fn bump(h: &Rc<Hit>)`), not an `&mut` into it, and assign or `replace` in place. An array in a handle is written by `a[i] = x` and `a[i] op= x`, which read and store the element in place; `a[i].f = x` borrows the element `&mut` (§3.7) and is rejected there: copy the element out, change it and store it back.
- **Replacing an owner in a handle or in a `shared` handler's state**, `c.cur = b`, `replace(&mut c.cur, b)` or `swap(&mut c.cur, &mut b)` with `cur: Box<Int>` (or an inner `Rc`, a `dyn` closure box, a `Vec`, an element of an array of boxes by `array_replace`), or `swap_in(&mut self.bx, b)` in a `shared` clause: a borrow through another copy of the handle, or a clause's result, may point into what it owns, which the write would free. Put the owner in a `Mutex` (`Rc<Mutex<Box<Int>>>`) and change it in `m.with_lock(|b| …)`, keep the value inline (`cur: Int`, written in place), or drop `shared` from the receiver. Borrowing into the owner and reading it stay allowed (`fn peek(&self) -> &Int`).

An `&mut` reached only through `&mut`, `Box` and owned locals, through an exclusive handler's `self`, or as the `Mutex` payload inside `with_lock`'s callback stays exclusive, as in Rust.

A borrow into an `Rc` or `Arc` payload also borrows the place holding the handle it went through, as `&*rc` borrows `rc` in Rust: while `s = &*c` lives, `c` is not replaced, reassigned or handed `&mut` to a callee (rule R-Loan), since dropping that copy could free what `s` points into. Another copy keeps the payload alive, so borrow through a clone that stays (`let d = rc_clone(&c); let s = &*d;`) or take the borrow after the replacement. Writing the payload in place beside the borrow stays allowed, and a `Ref` or `Gen` copy lends nothing: its target lives with its region.

```weir
struct Hit {
    count: Int,
}

struct Holder {
    total: &mut Int,
}

fn bump(h: &Rc<Hit>) {
    h.count +%= 1;
}

fn main() -> Int with Alloc {
    let n = 40;
    let hit = rc(Hit { count: 0 });
    let again = rc_clone(&hit);
    bump(&again);
    let held = rc(Holder { total: &mut n });
    let peek = &*held.total;
    *peek +% hit.count +% 1
}

//> outcome: value 42
//> trace:
```

### 2.6 `Option` and `Result`

`Option<T>` is `Some(T)` or `None`; `Result<T, E>` is `Ok(T)` or `Err(E)`. Both are ordinary enums of the prelude (§9), matched like any enum, and their methods (`is_some`, `unwrap_or`, `map`, `ok_or`, `and_then`, …) need no `use`; `o ?? d` gives an `Option`'s payload or a default evaluated only on `None` (§3.6). The combinators that call a closure (`map`, `and_then`, `filter`, `unwrap_or_else`, `map_err`, …) take it as a callback parameter (`f: fn(T) -> U`, §3.8), so it performs the capabilities in scope where it is written. An `Option<&T>`, such as a lookup's answer, turns into an `Option<T>` by `copied()` for a `copy` `T` and by `cloned()` (`with Alloc`) for a `Clone` one: `m.get(&k).copied() ?? 0`. `unwrap_or(d)` drops whichever of the payload and `d` it does not answer with no capability, so a default that owns memory is made only on the empty case: `o ?? String::new()` (``R-TypeBound: … `T`'s `drops` bound on `Option::unwrap_or` does not supply`` otherwise). Where its payloads are `Display` (§12), one prints as it is written: `Some(2)`, `None`, `Ok(1)`, `Err(absent)`. `o.unwrap()` and `o.expect("message")` panic on the empty case, so they need `Panic` in the row. On a `Result` they show the error they drop, as Rust's do: `r.expect("message")` on an `Err(NotFound)` halts with `message: NotFound`, the error by its `Debug` text (§12; a handler of the `Panic` sees `message` alone), so they need `E: Debug` (`impl Debug for MyError = DeriveDebug;`, else `R-Canon`), and `unwrap_err` and `expect_err` show the value of an `Ok`, needing `T: Debug`. Like `unwrap_or`, they drop it with no capability, so an error that owns memory (a `String`) is matched or mapped first (`R-TypeBound`). `e?` is §3.6.

```weir
use std::string::{println};

fn find(xs: &[Int], want: Int) -> Option<usize> {
    for x in xs, i in 0.. {
        if *x == want {
            return Some(i);
        }
    }
    None
}

fn main() -> usize with Panic, Stdout {
    let xs = [5, 7, 9];
    let at = find(&xs[..], 9).unwrap();
    let missing = find(&xs[..], 4) ?? 100;
    let r: Result<usize, Str> = find(&xs[..], 7).ok_or("absent");
    println(&find(&xs[..], 9));
    println(&r);
    println(&find(&xs[..], 4).ok_or("absent"));
    at + missing + r.unwrap()
}

//> Some(2)
//> Ok(1)
//> Err(absent)
//> outcome: value 103
//> trace:
```

### 2.7 Function types and `dyn`

```ebnf
fn_ty    = "fn" "(" ty,* ")" [ "->" ty ] [ "within" bexpr ] [ "portable" ] [ trow ] ;    (* `within`: what the closure may do, a limit (§6.7) *)
boxed_fn = "Box" "<" "dyn" ( "Fn" | "FnMut" ) "(" ty,* ")" [ "->" ty ] [ trow ] [ "+" "&" ] ">" [ "in" region ] ;
trow     = "with" ratom ( "," ratom )* ;    (* `ratom`: §5.4 *)
```

A parameter of type `fn(A) -> R` takes a closure or a function for the duration of the call: the closure borrows what it captures and cannot be stored or returned. Its row says which effects the closure may use; the code that calls the `fn` value supplies them. `Box<dyn Fn(A) -> R>` is a closure in a box, a value that can be stored, returned and called many times; `FnMut` lets it write what it captured. `dyn` is written only inside `Box<…>`. The third way to take a closure, a type parameter `F: Fn(A) -> R`, is §3.8.

A `Box<dyn Fn(A) -> R>` holds no borrow, as Rust's, whose `Box<dyn Fn>` is `'static`: its closure captures values, and a capture that is or holds a reference is an error (`R-Dyn`), so a struct of such boxes holds no borrow and can be handed `&mut` beside a borrow of a local. `Box<dyn Fn(A) -> R + &>` may capture references (`|x| x +% *p` with `p: &Int`), Rust's `+ '_`; a struct holding one may hold a borrow, and the checker follows it as any other (`R-Store`, `R-Loan`). The two are different types and neither converts to the other, even where Rust would turn a `'static` box into a `+ '_` one: a function returning a box that is stored with marked ones returns the marked type (`W-Type` says which way the two differ).

A borrow in a `Box<dyn Fn…>` parameter takes a borrow from any region, as Rust's elided `dyn Fn(&[T]) -> T` is `for<'a>`: `&[T]` and `&Buf<T>` there leave their region to each call, so a struct field `f: Box<dyn Fn(&[Int]) -> Int>` is handed a slice of a local array, of a heap `Buf` or of an arena's. The closure may neither keep such a borrow past the call nor return one: its result carries no borrow (`R-Dyn`). An owned parameter or the result with no `in` is in the caller's region, which a field writes `in heap`.

A function type's row ends at a comma that no atom follows, so the type needs no parentheses in a list: `fn comma_list<T>(p: &mut Parser, item: fn(&mut Parser) -> T with Alloc, Panic, close: Sym)`. The token after the comma decides it: a name goes on with the row unless it is a built-in type's (`Int`, `u8`, `Box`, …) or `fn` or `for`, or, in a parameter's or field's whole type, is followed by `:`, which starts the next parameter or field; anything else, `)`, `>`, `&`, `(`, ends it. A list that holds the type takes that comma, a trailing one included (`item: fn() with Alloc,)`). After the comma, any other name is still an atom, so `(fn() with Alloc, Point)` reads `Point` as an effect: parenthesise the `fn` type there, `((fn() with Alloc), Point)`, as a capability named after the first atom needs (`(fn() with a: Console, b: Console)`, which a parameter list would read as a parameter `b`). A parse error just past such a comma says the row ended there.

```weir
fn twice(f: fn(Int) -> Int) -> Int {
    f(f(1))
}

fn adder(n: Int) -> Box<dyn Fn(Int) -> Int> with Alloc {
    |x| x +% n
}

fn main() -> Int with Alloc {
    let step = 10;
    let add5 = adder(5);
    twice(|x| x +% step) +% add5(1)
}

//> outcome: value 27
//> trace:
```

## 3. Expressions

```ebnf
block   = "{" stmt* [ expr ] "}" ;    (* its value is the last expression's, else `()` *)
expr    = range [ "on_abort" ( block | name ) ] ;                       (* §3.12 *)
range   = coal [ ( ".." | "..=" ) coal ] ;                              (* §3.9 *)
coal    = binary [ "??" coal ] ;                                        (* §3.6 *)
binary  = unary ( binop unary )* ;                                      (* binop: levels 3 to 11 of §3.1 *)
unary   = ( "-" | "!" | "*" | "&" [ "mut" ] ) unary | postfix ;
postfix = primary ( "." name | "." int | "." name [ "::" targs ] "(" expr,* ")" | "(" expr,* ")"
                  | "[" expr "]" | "[" [ expr ] ".." [ expr ] "]" | "?" )* ;
primary = literal | path | "(" expr ")" | "(" expr "," expr,* ")" | block
        | struct_lit | array_lit | if | match | loop | while | for | with | closure
        | new | "destroy" name | "discard" name | "forget" name | "wrapping" block | "unsafe" block
        | "return" [ expr ] | "break" [ label ] [ expr ] | "continue" [ label ] ;
literal = int | byte | float | string | bstring | fstring | "true" | "false" | "()" ;
path    = ( name | Name ) ( "::" ( name | Name ) )* [ "::" targs ]
        | "Self" "::" ( name | Name ) ;                               (* in an `impl`: the item of its type, §5.7 *)
struct_lit = ( path | "Self" ) "{" ( name [ ":" expr ] ),* "}" ;          (* `f` alone is `f: f` *)
array_lit  = "[" expr ";" expr "]" | "[" expr,* "]" ;
if      = "if" cond block [ "else" ( block | if ) ] ;
cond    = expr | test ( "&&" test )* ;                                  (* `if let`, `while let`: §3.4, §4.4 *)
test    = expr | "let" pattern "=" expr ;                               (* a `let`'s ends before `&&` and `||` *)
```

Blocks, `if` and `match` are expressions. Operands are evaluated left to right, one that is lent (`&f()`, `f().m()`) among them wherever it stands: `add(next(), &next())` runs the two calls as written, and the value lent lives to the end of the block. In the condition of an `if` or `while` (the expression after `=` of an `if let` or `while let` included) and the subject of a `match`, a struct literal must be in parentheses. `match`, the loops and `with` are in §4 and §6.4.

### 3.1 Operators

From the tightest binding to the loosest. All binary operators but `??`, the comparisons and ranges associate to the left; `??` associates to the right, and comparisons chain (below).

| level | operators | on | behaviour |
|---|---|---|---|
| 1 | `x.f` `x.m()` `f(x)` `x[i]` `x?` | | postfix |
| 2 | `-x` `!x` `*x` `&x` `&mut x` | | prefix; `!` is logical on `Bool` and bitwise on integers; `-x` on an integer is `0 - x` |
| 3 | `*` `/` `%` | integers | **trap**: `*` on overflow, `/` and `%` on a zero divisor or `MIN / -1` |
| 3 | `*%` | integers | wraps |
| 3 | `*\|` | integers | saturates at the type's bounds |
| 4 | `+` `-` | integers | **trap** on overflow |
| 4 | `+%` `-%` | integers | wrap |
| 4 | `+\|` `-\|` | integers | saturate |
| 3, 4 | `*` `/` `%` `+` `-` | floats | IEEE 754; never trap |
| 5 | `<<` `>>` | integers | **trap** when the shift amount is negative or not below the type's width; `>>` is arithmetic on signed types. The amount has the shifted value's type or any unsigned integer type (`1usize << lg` with `lg: u64`), and is typed on its own: its literals take the type of the rest of it (`x << (64 - s)` with `x: u64`, `s: usize` is a `usize` amount), an amount of literals alone the shifted value's (`x << 3`). On a `Simd` the amount is one value of the lane type, every lane's (`v >> 4`, proved without `Panic` as a scalar shift is), or a vector, one per lane, which always needs `Panic` |
| 6 | `&` | integers, `Bool` | bitwise and; on `Bool` both sides are evaluated |
| 7 | `^` | integers, `Bool` | bitwise exclusive or |
| 8 | `\|` | integers, `Bool` | bitwise or; on `Bool` both sides are evaluated |
| 9 | `==` `!=` `<` `<=` `>` `>=` | both operands of one type | numbers and `Bool` directly; any other type through its `Eq` or `Ord` impl (§5.8), two slices `&[T]` element by element through `T`'s, so of `f64` or `&[U]`, which have none, in a loop; `lo <= i < hi` chains |
| 9 | `x in lo..hi` `x in lo..=hi` | `x` and the ends of one type | `lo <= x < hi` (`x <= hi` for `..=`), `x` evaluated first; makes no range |
| 9 | `e is p` | a pattern of `e`'s type that binds nothing | whether `e` matches `p` (§4.2); `e`, a place, is only read |
| 10 | `&&` | `Bool` | evaluates its right side only if the left is `true` |
| 11 | `\|\|` | `Bool` | evaluates its right side only if the left is `false` |
| 12 | `??` | `Option<T>` on the left, `T` on the right | the payload of a `Some`, else the right side, evaluated only on `None` (§3.6) |
| 13 | `..` `..=` | integers | a range (§3.9); not associative |
| 14 | `e on_abort { … }` | | a guard (§3.12) |

The bitwise operators bind tighter than the comparisons, unlike C: `a & m == 0` is `(a & m) == 0`. A closure after a binary operator takes a space, `a + |x| x`, because `+|` is one operator.

**Comparison chains and `in`** [from Python]. `a < b <= c` is `a < b && b <= c`, with each operand evaluated once, left to right, and the chain stops at the first comparison that is `false`, before the next operand is evaluated: `0 <= i < v.len()` tests both bounds. A chain may be as long as you like, and runs one way: all of its operators are `<` and `<=`, or all `>` and `>=`. A chain mixing directions (`a < b > c`), and `==` or `!=` with any other comparison (`a == b == c`), is an error that says to join the comparisons with `&&`; `(a == b) == c` compares a `Bool`. `x in lo..hi` asks whether `x` lies in the range, `lo <= x && x < hi`, and `x in lo..=hi` includes `hi`; `x` is evaluated first, then `lo`, then `hi` only if `x >= lo`. The range is written there, both ends (`x in r` for a range value `r` is an error), and its ends sit at the comparisons' level, so `x in 0..n + 1 && ok` is `(x in 0..(n + 1)) && ok`. `in` does not chain with a comparison or another `in`. A chain or `in` gives the same facts as the comparisons written out (§3.7): `if i in 0..v.len() { v[i] }` needs no `Panic`, and a `requires` or `ensures` may write `requires 0 <= i < n` or `requires i in 0..n`. An operand compared twice that calls a function is bound to a local first, so in `if lo < f() < hi` the facts that pass through `f()`'s value (`lo < hi`) hold in the branch, but not after a `&&`, in a `while` condition or anywhere else a condition is no `if`'s first. Each operand keeps the value it had where it is written, even when a later operand's call writes it through a borrow or a closure: in `x < bump() < y` and `x in lo()..hi`, `x` is copied into a local before the call runs. That moves a value that is not `copy`, so compare `String`s around a call by reference, `&lo <= &name() < &hi`.

```weir
fn is_digit(c: u8) -> Bool {
    c in b'0'..=b'9'
}

fn digits(a: u8, b: u8) -> Bool {
    a in b'0'..=b'9' && b'0' <= b <= b'9'
}

fn get(v: &[Int], i: usize) -> Int {
    if 0 <= i < v.len() { v[i] } else { 0 }
}

fn main() -> Int with Panic {
    let xs = [4, 5, 6];
    let n = if is_digit(b'7') && digits(b'1', b'9') && !digits(b'1', b'x') { 1 } else { 0 };
    n + get(&xs[..], 2) + get(&xs[..], 3)
}

//> outcome: value 7
//> trace:
```

**A pattern test, `e is p`** [`matches!` from Rust, as an operator]. It is the `Bool` of `match e { p => true, _ => false }`, with every pattern of §4.2 that binds nothing: `o is Some(_)`, `op is Add | Sub`, `n is 1..=9`, `(a, b) is (0, _) | (_, 0)`, `&line[..] is [b'#', ..]`. A place it tests is only read, so an owning value is whole after it. A name in `p` would bind a value nothing could read, so it is `S-Match`: compare with `==`, or take the value with `if let` (§3.4). It binds as a comparison does and chains with none: `!` needs parentheses, `!(o is None)`, and `o is None || n is 0` needs none. In a condition, a `for` head or a `match` scrutinee, where `{` opens the body, a struct pattern after `is` is parenthesised with its test. `is` is a word of the language only after an operand; a local, a field or a function may be named `is`.

```weir
enum Op: copy {
    Add,
    Sub,
    Neg,
    Push(Int),
}

struct Point: copy {
    x: Int,
    y: Int,
}

fn takes_two(op: Op) -> Bool {
    op is Add | Sub
}

fn main() -> Int {
    let ops = [Op::Push(2), Op::Push(0), Op::Sub, Op::Neg];
    let n = 0;
    for op in ops { if takes_two(op) || op is Push(1..) { n +%= 1 } }
    let p = Point { x: 0, y: 4 };
    if (p is Point { x: 0, .. }) && !(n is 0) { n +%= 10 }
    n
}

//> outcome: value 12
//> trace:
```

**What "trap" means.** A trapping operator performs the `Panic` effect when it fails, so the function needs `Panic` in its row (§5.4). In a function *without* `Panic`, `+`, `-`, `/`, `%`, `<<` and `>>` are accepted only where the checker can prove, from the comparisons that dominate the operation, that it cannot fail, and `*` is not accepted at all: write `*%`, `*|` or `checked_mul`. A division or remainder by a divisor proved neither `0` nor `-1` (a literal such as `2` or `-3`, a `const`) needs nothing of its dividend, so `(a +% 5) % 11` and `g(x) / 2` are accepted as `a % 11` is, and a shift needs facts of its amount alone. An unproved `a + b` on two `u8` is ``R-OverflowFact: `+` may overflow: no fact bounds `a + b` within `u8`; put `Panic` in the row to trap instead, use a wrapping or `checked_` form, or establish it with a dominating `if` ``; in a body whose row its trait fixes (the method of an impl of a trait with no associated row), where no `Panic` can be added, it names the trait and offers the wrapping and `checked_` forms instead. A closure literal's row is its own (§3.8), so `.map(|x| x + 1)` traps where `Panic` is in scope. Inside `wrapping { … }`, `+`, `-` and `*` on integers wrap. Every integer type also has the methods `checked_add`, `checked_sub`, `checked_mul`, `checked_div` and `checked_rem`, which answer `None` where the operator would trap, and `saturating_add`, `saturating_sub` and `saturating_mul`.

```weir
fn average(a: u8, b: u8) -> u8 {
    // No `Panic` here: the sum is done wide, and 2 is a nonzero divisor.
    let wide = u16::from(a) +% u16::from(b);
    (wide / 2).wrap::<u8>()
}

fn main() -> Int with Panic {
    let x: u8 = 250;
    let wrapped = x +% 10;
    let clamped = x +| 10;
    let checked = x.checked_add(10).is_none();
    let hash = wrapping { x * 31 + 7 };
    let flag = 0b0110 & 0b0100 == 0b0100;
    if checked && flag {
        event("before the trap");
    }
    let trapped = x + 10;
    Int::from(wrapped) + Int::from(clamped) + Int::from(hash) + Int::from(average(x, trapped))
}

//> outcome: halt "integer overflow" at 17:19
//> trace: before the trap, fatal:integer overflow
```

The run stops at `x + 10`: the root's `Panic` handler halts the program and names the place. An iterator's `sum()` and `product()` trap the same way, and have `Panic` in their row; `wrapping_sum()` and `wrapping_product()` are their `+%` and `*%` forms (§12).

### 3.2 Assignment

```ebnf
assign = place assign_op expr ";" ;
assign_op = "=" | "+=" | "-=" | "*=" | "/=" | "%=" | "+%=" | "-%=" | "*%=" | "+|=" | "-|=" | "*|="
          | "&=" | "|=" | "^=" | "<<=" | ">>=" ;
place  = name | place "." name | place "." int | "*" place | place "[" expr "]" ;
```

Assignment is a statement, not an expression. Each compound form `x op= e` computes `x = x op e` with the operator `op` of §3.1, and so traps, wraps or saturates as `op` does: `+=`, `-=`, `*=`, `/=` and `%=` trap; `+%=`, `-%=` and `*%=` wrap; `+|=`, `-|=` and `*|=` saturate; `&=`, `|=` and `^=` are bitwise, on a `Bool` too (`any |= f(x)` always calls `f`); `<<=` and `>>=` shift and trap as `<<` and `>>` do. It evaluates `e` before the place, as Rust does on its primitive types: in `a[i] += e` an `e` that halts does so before an out-of-bounds `i` is reported, where `a[i] = a[i] + e` reports the index first; the stored value is the same. So `x /= e` and `x %= e` on integers halt on a zero divisor (`halt "division by zero"`) and on `MIN / -1` where the row has `Panic`, and without `Panic` are accepted only where the facts prove the divisor is neither: a literal divisor such as `2` is, and an unconstrained `d` is ``R-OverflowFact: `/` may overflow or divide by zero``. On floats `+=` to `%=` are the IEEE operations and never trap; the others are integer-only. `<<=` and `>>=` are written without a space inside them, as `<<` and `>>` are. Assigning to a local that owns a value destroys the old value first.

```weir
fn halve(x: Int) -> Int {
    // No `Panic` here: 2 and 7 are nonzero divisors, and neither is -1.
    let y = x;
    y /= 2;
    y %= 7;
    y
}

fn main() -> Int with Panic {
    let p = (1, 2);
    let a = [1, 2, 3];
    p.0 += 10;
    p.1 *= 4;
    a[0] -= 1;
    a[2] /= 2;
    a[1] %= 2;
    p.0 + p.1 + a[0] + a[1] + a[2] + halve(100)
}

//> outcome: value 21
//> trace:
```

Where `+=` would halt, `+%=` wraps and `+|=` clamps; none of these needs `Panic` (the shift amount `2` is a literal below the width):

```weir
fn main() -> u8 {
    let w: u8 = 250;
    w +%= 10;
    let s: u8 = 250;
    s +|= 10;
    let b: u8 = 0b1100;
    b &= 0b1010;
    b <<= 2;
    b ^= 1;
    w +% s +% b
}

//> outcome: value 36
//> trace:
```

### 3.3 Calls and method calls

```ebnf
call   = path [ "[" name,* "]" ] "(" expr,* ")" ;
method = expr "." name [ "::" targs ] "(" expr,* ")" ;
```

A call passes its arguments by value: a `copy` value is copied (an `&mut`, or a `copy` value holding one, as a reborrow through the place it is read from, §2.4), any other is moved, and a borrow is written `&x` or `&mut x`. A literal needs no `&`: where the callee declares a `&T`, a number, a `Bool`, a `char` or a `Str` written as the argument is borrowed, and so is any `Str` value, a view already (`println("text")`, `v.contains(3)`, `m.get(name)` with `name: Str`); another value there is written `&x` (``error[S-Type]`` or `W-Type`, with the edit). A reference argument is weakened to the reference its parameter declares: an `&mut T` where `&T` is declared is passed as `&*x`, an `&Box<T>` or `&mut Box<T>` where `&T` is declared as `&**x` (`&mut Box<T>` for `&mut T` as `&mut **x`, every `Box` layer taken apart), so `size(m)` takes `m: &mut HashMap` and `eval(a)` takes `a: &Box<Expr>`. The callee's declared parameter type and the argument's type decide it: a parameter that is a bare type parameter is never weakened, `&T` over a type parameter never takes a `Box` apart, and an `&T` is never passed where `&mut T` is declared. The same weakening applies where a `let` writes its type, at a `return` (to the declared result type) and at a struct literal's field: `let r: &Buf<Int> = v;` takes `v: &mut Buf<Int>`, and `return b;` and `View { n: b }` take `b: &Box<Node>` for `&Node`; and at a function body's tail; elsewhere (an assignment, an inner block's tail) ``error[W-Type]`` offers `&*x` (surface.md §8). A byte view is a `&[u8]`, one type whatever holds the bytes: `&v[a..b]` of a `Buf<u8>` is one, and generic code over `&[T]` takes one at `T = u8` (decision 14974). Wherever a view `&[T]` (`&mut [T]`) is expected, `&a` (`&mut a`) of an array `[T; N]` written there is the array's view, as Rust unsizes `&[T; N]`; and `&v` (`&mut v`) of a `Buf<T>`, or a `b: &Buf<T>` (`&mut Buf<T>`) itself, is its whole view, `&v[..]` with no bounds check, holding the same loan, as Rust unsizes `&Vec<T>` (an `&mut` viewed shared where `&[T]` is expected; never a bare owned `Buf`, and never a shared one where `&mut [T]` is expected). Type arguments are inferred, or written with a turbofish, `f::<T>(x)`. The capabilities of the callee's row are not written: each is supplied from the innermost handler or row entry in scope that provides its effect (`f[c](x)` names them explicitly, in row order). `x.m(a)` looks `m` up on the type of `x`, through references and through `Box`, `Rc` and `Arc`, and borrows `x` as the method's receiver asks: a method the type declares, else one a trait gives it. Only where neither exists, a slice, an array or a `Buf` (a byte view, a `[u8; N]` and a `Buf<u8>` among them) takes `std::slice`'s function `m` on its view, bytes (a byte view, a `[u8; N]`, a range of one, and a `Buf<u8>`) for a name `std::slice` lacks `std::bytes`' on their view, and an `Iterator` `std::iter`'s over `&mut I` (`it.unzip()`, `it.try_collect()`; surface.md §10). `T::m(a)` calls a method that has no receiver.

```weir
struct Stack {
    top: Int,
}

impl Stack {
    fn new() -> Stack {
        Stack { top: 0 }
    }

    fn set(&mut self, x: Int) {
        self.top = x;
    }
}

fn pick<T: copy>(a: T, b: T, first: Bool) -> T {
    if first { a } else { b }
}

fn main() -> Int {
    let s = Stack::new();
    s.set(4);
    pick::<Int>(s.top, 0, true) +% pick(1, 2, false)
}

//> outcome: value 6
//> trace:
```

### 3.4 `if`, blocks and `wrapping`

An `if` without `else` has type `Unit`. A block's value is its last expression when no `;` follows it; a block without one has type `Unit`, or `!` when one of its statements has type `!` (`{ return 0; }`), so such a block as a `match` arm or an `if` branch leaves the others to give the type. `wrapping { … }` is a block in which `+`, `-` and `*` on integers wrap (hashes, checksums); `/`, `%` and the shifts are not allowed inside it.

`if let pattern = e { a } else { b }` tests one pattern (§4.2): it is `match e { pattern => { a }, _ => { b } }`, so `a` runs with the pattern's names bound when `e` matches and `b` runs otherwise; the names are in scope in `a` only. Without `else` the other arm is `()`, and the form has type `Unit`. `else if let …` and `else if c` chain as `else if` does. A `let` may stand among the tests of an `&&` chain, `if let Some(i) = at && i < v.len() && let Word(w) = &v[i] { … }`: each name is in scope in the tests to its right and in `a`, which may rely on what every test found, and `b` runs where any fails; `||` and `??` beside a `let` are `S-Parse`. `e` is a `match` subject (§4.3): written `&e` or `&mut e`, or of a reference type, it is borrowed and the names are references into it; otherwise it is moved, whichever branch runs, so a chain of `if let`s over one owned value borrows it (`if let A(x) = &v { … } else if let B(y) = &v { … }`) or is a `match`. A pattern that matches every value is accepted; its `else` then never runs, and is checked as any code is.

```weir
fn sign(x: Int) -> Int {
    if x < 0 { -1 } else if x == 0 { 0 } else { 1 }
}

fn main() -> Int {
    let h = {
        let seed: u32 = 2166136261;
        wrapping { seed * 16777619 + 1 }
    };
    if h > 0 {
        event("hashed");
    }
    sign(-5) +% sign(Int::from(h)) +% 2
}

//> outcome: value 2
//> trace: hashed
```

```weir
enum Shape {
    Circle(Int),
    Rect(Int, Int),
    Dot,
}

fn area(s: &Shape) -> Int {
    if let Circle(r) = s {
        *r *% *r *% 3
    } else if let Rect(w, h) = s {
        *w *% *h
    } else {
        event("no area");
        0
    }
}

fn main() -> Int {
    let found = Some(4);
    if let Some(_) = found {
        event("found");
    }
    let (c, r, d) = (Circle(1), Rect(2, 5), Dot);
    let side = if let Rect(w, _) = r { w } else { 0 };
    area(&c) +% area(&d) +% side
}

//> outcome: value 5
//> trace: found, no area
```

### 3.5 Conversions

| form | result | accepted |
|---|---|---|
| `D::from(x)` | `D` | only where every value of the source fits on every target (`Int::from(7u8)`, `f64::from(1.5f32)`); `Int::from(n)` of a `usize` is rejected (rule R-Convert), since a `usize` may exceed an `Int` |
| `D::try_from(x)` | `Option<D>` | integer to integer, integer to float, float to integer, integer to or from `char`: `Some` when the value is represented exactly |
| `x.wrap::<D>()` | `D` | integers: keeps the low bits |
| `x.sat::<D>()` | `D` | to an integer: clamps to its range (a float is truncated toward zero) |
| `x.nearest::<D>()` | `D` | to a float: the nearest value |

A `char` converts to and from integers only, by `from` and `try_from`, never by `wrap`, `sat` or `nearest` and never to or from a float. `u32::from(c)` (and `u64`, `i32`, `i64`, `usize`, `isize`, `Int`) gives its scalar value; `u8::try_from(c)` and `u16::try_from(c)` test that it fits. Of the integers only a `u8` converts with `char::from(b)` (every byte is the scalar value of the same number, Latin-1); any other goes through `char::from_u32(u)` (or `char::try_from(x)`), `None` for a surrogate or a value past `0x10FFFF`. Inside `unsafe`, `char::from_u32_unchecked(u)` makes the `char` without the test, asserting `u` is a scalar value; `weir run` checks the assertion every time.

None of them traps or needs a capability. There is no `as`: `x as u8` is ``S-Parse: Weir has no `as`: use `T::from(x)`, `T::try_from(x)`, `x.wrap::<T>()` or `x.sat::<T>()` ``, at the `as`.

```weir
fn main() -> Int with Panic {
    let big = 300;
    let exact = Int::from(200u8);
    let fits = u8::try_from(big).is_some();
    let low = big.wrap::<u8>();
    let top = big.sat::<u8>();
    let third = (10.0 / 3.0).sat::<Int>();
    let ratio: f64 = big.nearest::<f64>();
    if fits { 0 } else { exact + Int::from(low) + Int::from(top) + third + ratio.sat::<Int>() }
}

//> outcome: value 802
//> trace:
```

```weir
fn main() -> Int {
    let c = 'é';
    let code = u32::from(c);
    let latin = char::from(b'A');
    let next = char::from_u32(code +% 1) ?? c;
    let surrogate = char::from_u32(0xD800).is_none();
    let byte = u8::try_from('😀').is_none();
    if surrogate && byte && latin == 'A' { Int::from(next) } else { 0 }
}

//> outcome: value 234
//> trace:
```

### 3.6 `?`

`e?` on a `Result<T, E>` gives the `T` of an `Ok`. On an `Err(e)`, in a function or closure whose result type is a `Result<U, D>`, it returns `Err(e)` from it, as in Rust: `D` is `E`, or an enum with a conversion variant `from V(E)` (§5.3) and the `Err` returned is `D::V(e)`; any other `D` is an error naming both types. The result type decides, not what is in scope: such a function returns its errors even with a `Throw` in its row. That `return` is an error exit: values with destructors are destroyed as at any `return`, and a `linear` value whose type names `#[on_abort = f]` is consumed by `f`, as on an abort (§3.12); any other `linear` value still live there is an error (R-Linear), its note at the `?`. Anywhere else, `e?` throws `e` through the `Throw<E>` capability in scope (§9.2): the enclosing function's row names it, or a handler around the expression catches it. `e?` on an `Option<T>` gives the `T` of a `Some` and on `None` returns `None` from the enclosing function, which must itself return an `Option`; elsewhere, `o.ok_or(err)?` turns the `None` into a throw. `std::result::catch` runs a closure and turns what it throws back into a `Result`. Where `e?` (or `e.expect(m)`, `e.unwrap()`) is expected to give a type in a named region and `e`'s call leaves the region of its result open, the call takes that region, as it would written alone: `let b: Buf<u8> in s = d.read_all(p)?;` reads the file into `s`, served by `Alloc in s` (§7).

```weir
use std::result::{catch};

fn half(x: Int) -> Result<Int, Str> {
    if x % 2 == 0 { Ok(x / 2) } else { Err("odd") }
}

fn quarter(x: Int) -> Int with Throw<Str> {
    let h = half(x)?;
    half(h)?
}

fn halves(a: Int, b: Int) -> Result<Int, Str> {
    Ok(half(a)? +% half(b)?)
}

fn first_even(a: Option<Int>) -> Option<Int> {
    let x = a?;
    if x % 2 == 0 { Some(x) } else { None }
}

fn main() -> Int {
    let n = first_even(Some(4)) ?? 0;
    let s = match halves(4, 3) {
        Ok(v) => v,
        Err(m) => {
            event(m);
            0
        },
    };
    match (catch(|| quarter(12)), catch(|| quarter(6))) {
        (Ok(q), Err(m)) => {
            event(m);
            q +% n +% s
        },
        _ => -1,
    }
}

//> outcome: value 7
//> trace: odd, odd
```

Where `?` throws and no `Throw<E>` for the operand's own error type is in scope, it converts: an enum may declare a variant `from V(X)` (§5.3), and if exactly one `Throw<D>` in scope is of an enum `D` with such a variant for the operand's `X`, the `Err(x)` is thrown as `D::V(x)`. Two such enums in scope are an error that names both and `.map_err(…)`, the way to pick one. A conversion is one step: a `from V(X)` whose `X` converts a `Y` does not convert the `Y`. Only `?` converts; `throw(e)` throws the type it is given. Under `catch` whose error type nothing fixes, `?` keeps its operand's type (the closure's `Throw<E>` takes it); with `let r: Result<T, D> = catch(…)` it converts.

```weir
use std::result::{catch};

enum ParseError: copy {
    Empty,
}

enum RangeError: copy {
    TooBig(Int),
}

enum ConfigError: copy {
    from Syntax(ParseError),
    from Bounds(RangeError),
}

fn digit(x: Int) -> Result<Int, ParseError> {
    if x < 0 { Err(Empty) } else { Ok(x) }
}

fn small(x: Int) -> Result<Int, RangeError> {
    if x > 9 { Err(TooBig(x)) } else { Ok(x) }
}

fn setting(x: Int) -> Int with Throw<ConfigError> {
    small(digit(x)?)?
}

fn main() -> Int {
    match (catch(|| setting(7)), catch(|| setting(12)), catch(|| setting(-1))) {
        (Ok(a), Err(Bounds(TooBig(b))), Err(Syntax(Empty))) => a *% 100 +% b,
        _ => -1,
    }
}

//> outcome: value 712
//> trace:
```

`a ?? b` takes an `Option<T>` and gives the `T` of a `Some`; on `None` it evaluates `b`, a `T`, and gives that. It is the `match` it reads as, `match a { Some(v) => v, None => b }`: `a` is evaluated once, `b` only on `None`, and `b` is no closure, so it performs what is in scope, may `return`, `break`, `continue`, throw or panic, and a `return` or `?` in it leaves the enclosing function. So `o ?? d` is a default made only when needed, and `let x = o ?? return None;` (or `?? continue`, `?? break`) is the one-case form of `let Some(x) = o else { … };` (§4.1). `??` binds more loosely than `||` and more tightly than a range, and associates to the right: `a ?? b ?? c` tries `a`, then `b`, then gives `c`. The first of two `Option`s that holds a value is `a.or(b)`: `a ?? b` with `b` an `Option` too is an error that says so. Where the `??` is expected to give a type, as under `let x: T = …`, that type constrains the payload and the fallback. A call that leaves the payload region open takes it from the expected type, as for `?`. `x??` is the operator: two `?` in a row are written `(x?)?`. The left side is an `Option`; a `Result` there is an error naming `r.ok() ?? d`.

```weir
fn lookup(xs: &[Int], i: usize) -> Option<Int> {
    if i < xs.len() { Some(xs[i]) } else { None }
}

fn fallback(d: Int) -> Int {
    event("fallback");
    d
}

fn either(xs: &[Int], i: usize, j: usize) -> Option<Int> {
    let x = lookup(xs, i) ?? lookup(xs, j) ?? return None;
    Some(x +% 1)
}

fn main() -> Int {
    let xs = [5, 7, 9];
    let total = 0;
    for i in 0..4 {
        total +%= lookup(&xs[..], i) ?? continue;
    }
    let a = lookup(&xs[..], 1) ?? fallback(100);
    let b = lookup(&xs[..], 8) ?? fallback(100);
    let c = either(&xs[..], 8, 0) ?? 0;
    let d = either(&xs[..], 8, 9) ?? -1;
    total +% a +% b +% c +% d
}

//> outcome: value 133
//> trace: fallback
```

### 3.7 Indexing and the facts it needs

`a[i]` reads element `i` of an array, a byte view, a slice or a `Buf`; the index is a `usize`, or a `u8`, `u16` or `u32`, which stands for `usize::from(i)`, and so is each end of a range `a[lo..hi]`. A method's index (`v.remove(i)`, `v.get(i)`) is a `usize`. A base of another type is `S-Type` at the index (`` cannot index a value of type `T` ``): a `Mutex`'s payload is indexed inside its lock, `m.with_lock(|a| a[i])` (§9.5). It copies the element, so the element type must be `copy`; `&a[i]` and `&mut a[i]` borrow it instead, and `&a[lo..hi]` is the view of a part (a bound left out is the start or the end). A place that goes through an index is reached as it is used, as in Rust: `v[i]` as a method's receiver or as the base of a field (`v[i].items`, `v[i].pair.0`, `(*v[i].bx).n`) is written through `&mut v[i]` by a `&mut self` method, an assignment or a `&mut` taken, so `v[i].items.push(x)`, `self.nodes[i].val.as_mut()` and `v[i].n = 5` change the element in place, and read through `&v[i]` by a `&self` method or a `&` taken, so `v[i].contains(…)` of a `Buf<String>` copies nothing. A range `w[lo..hi]` is a view: as a receiver it is borrowed whatever its method, so `w[1..].len()` is `(&w[1..]).len()`. An argument may read the container's length, `v[i].items.push(v.len())`, as `v.push(v.len())` may (docs/idioms.md §12); a write through a shared base, `self.nodes[i].items.push(x)` in a `&self` method, is `W-Type`, naming that borrow. With `Panic` in the row, an index out of range traps. Without it, each index must be *proved* in range: the checker keeps the facts that dominating comparisons and loop bounds establish (`if i < a.len()`, `for i in 0..a.len()`) and rejects an index no fact covers (rule R-EntryFact). An index that is an operation counts by the bounds the operation puts on its result: `b[c & 31]` (a mask at least `0` bounds it), `digits[usize::from(x >> 4)]` of a `u8` `x` (at most `255 >> 4`), `b[i / 2]` under `i < 64`, `b[i % n]` under `0 < n` and `i < 32`, and `if a < b { a } else { b }`, at most each; `usize::from` keeps the value (R-OverflowFact clauses 17–19). A function can state the fact it needs of its callers with `requires`, and promise a bound on its result with `ensures`, so an index that is a call counts by its callee's `ensures` (`kids[upto(&keys, k)]` under `ensures result <= 31`); a function that declares none promises nothing, its result bounded only by its type (§5.1). Two `&mut` elements of one slice or `Buf` live at once where the facts tell their indexes apart: distinct literals, `i < j`, `j == i + 1`, or `i != j` (after `if i == j { return }`, or in the `else` of `i == j`); an index the facts cannot separate ends the first borrow (rule R-Disjoint; docs/idioms.md §4). An array's elements are one place to the checker: two `&mut` into one array at once are refused, even at distinct literal indexes.

```weir
fn get_or(xs: &[Int], i: usize, default: Int) -> Int {
    if i < xs.len() { xs[i] } else { default }
}

fn at(xs: &[Int], i: usize) -> Int with Panic {
    xs[i]
}

fn main() -> Int with Panic {
    let a = [10, 20, 30];
    let middle = &a[1..];
    get_or(&a[..], 7, -1) + middle[0] + at(&a[..], 3)
}

//> outcome: halt "index out of bounds: the len is 3 but the index is 3" at 6:5
//> trace: fatal:index out of bounds: the len is 3 but the index is 3
```

### 3.8 Closures

```ebnf
closure = [ moves ] "|" ( ( name | alt ) [ ":" ty ] ),* "|" [ "->" ty ] [ row ] ( expr | block ) ;   (* `alt`: a pattern, §4.2 *)
moves   = "move" "(" ( name [ "on_abort" ( block | name ) ] ),* ")" ;
```

A closure literal means one of three things, decided by the type it is passed for:

| expected type | the closure | captures |
|---|---|---|
| `fn(A) -> R` | lives for the call it is passed to; may use the capabilities of the code around it | borrowed |
| a type parameter `F: Fn(A) -> R` | a value of a type of its own: stored, returned, called as `f(x)` in code whose row names `F::E`; its row is what its body performs of the capabilities in scope where it is written, supplied by the code that calls it | `copy` locals copied, others borrowed, a method's `self` as any local; an `&mut` is lent on by each use, and one the closure only reads through is captured as `&*t`, so other shared borrows of it stay live |
| `Box<dyn Fn(A) -> R>` (`FnMut`, `+ &`), or `Box::new` of the closure there | allocated (needs `Alloc`); stored, returned, called as `f(x)`; a borrow in `A` comes from any region at each call (§2.7) | `copy` locals copied into the box, anything else refused (R-Dyn); a reference only into a `+ &` box (§2.7) |

A parameter is a name or a pattern that matches every value, as a `let`'s is (§4.1) [from Rust]: `|(a, b)| a + b` takes a pair apart, `|&x| x` copies out of a borrow, `|Pt { x, .. }| *x` over a `&Pt` borrows a field. An or-pattern there is written in parentheses, since `|` ends the list.

Every one of the three is called as `f(x)`; a field holding a box or a value of a bounded type is called `(s.f)(x)`, since `s.f(x)` calls a method `f`. Under a bound `F: Fn(A) -> R`, `f(x)` is the bound's method `call` (Rust's `FnMut::call_mut`), which takes `f` by `&mut` (a method calling a closure its struct holds takes `&mut self`; through `&self` it is `S-Type`), and each argument is typed from `A` as a function's argument is from its parameter, so `f(1)` under `Fn(u8) -> u8` passes a `u8`. Writing `f.call(x)` means the same, but is not needed. A closure a `let` names is passed for such a bound by its name, `xs.iter().any(big)`, and a closure passed for one may call it, `|x| big(x) && x < 9`, but not under a `with` that would have it perform on another handler than where it is written (`S-Cap`); a `fn(…)` parameter does neither, being no value. A call with another number of arguments than the bound's is `S-Type`, and so is a call of a value of any other type, or of a type parameter with no `Fn` bound.

**`return` and `?` leave the closure**, whichever of the three it is, as in Rust: `return e` in a closure's body makes `e` the closure's result, and `?` returns `None`, or the `Err` converted as §3.6 says, from the closure when the closure's result type is an `Option` or a `Result`, never from the code around it. That result type is the one written after the bars, else the expected type's: a closure passed for `F: Fn(u32) -> Option<u32>` answers an `Option<u32>`, so `|x| { let y = half(x)?; Some(y +% 1) }` needs no annotation there. Where nothing has fixed it when the `?` is reached (a closure `map` stores, whose result is its own), write it, `|x| -> Option<u32> { … }`: the message says so, and a `?` on a `Result` there throws through a `Throw` in scope instead, as it does outside a `Result` function (§3.6). What the body owns at the exit is dropped there, and a linear value is consumed by its `#[on_abort]` consumer, as at a function's early return. `break` and `continue` never cross the bars (`W-Exit`): a closure written in a loop is a body of its own, and a `return` in a closure written inside another leaves the inner one.

A `move(x, …)` list before the bars moves the named locals into the closure; it is for a closure handed to an operation that keeps it past the call, such as a task given to an executor (`spawn(move(conn) || serve(conn))`). An `on_abort` block after a name says what to do with the value if the task is cancelled before it starts. Without one, a closure never moves a value that is not `copy`: there is no `FnOnce`, and the three forms above copy or borrow what they capture.

The row of a closure passed for `F: Fn(A) -> R` is its trait's associated row `F::E` (§5.8): the effects its body performs that the code around it holds, plus `Panic` when its arithmetic may trap, so `(0..10).iter().map(|x| x + 1)` is accepted. The capabilities are supplied where the closure is called (where an iterator is pulled, by a `for` or a consumer), not where it is written, so a `for` over `map(|x| x + 1)` in a function without `Panic` is `S-Cap` at the `for`. The body may allocate and free: `.map(|x| Box::new(x))` boxes with the `Alloc` of the code that pulls it, in the region that `Alloc` serves, and a closure that destroys an owned item, `xs.into_iter().map(|s| s.byte_len())` over `String`s, takes `Free` into its row. Allocating into a region the closure captured from elsewhere (`v.push(x)` with `v` in an arena) is `S-Cap`. The body may not name a capability of the code around it (`a.log(x)` is `S-Cap`; perform it by effect, `log(x)`), nor use a trait (`S-Cap`).

```weir
struct Scaler<F: Fn(Int) -> Int> {
    f: F,
}

fn apply(x: Int, f: fn(Int) -> Int with Panic) -> Int with Panic {
    f(x)
}

fn keep<F: Fn(Int) -> Int>(f: F) -> Scaler<F> {
    Scaler { f }
}

fn main() -> Int with Panic, Alloc {
    let k = 3;
    let borrowed = apply(5, |x| x * k);
    let s = keep(|x| x +% k);
    let boxed: Box<dyn Fn(Int) -> Int> = |x| x -% k;
    borrowed + (s.f)(1) + boxed(10)
}

//> outcome: value 26
//> trace:
```

### 3.9 Ranges

`a..b` runs from `a` up to but not including `b`; `a..=b` includes `b`. In a `for` head a range of integers is a counted loop (§4.4), written there or held in a value (`fn rows(b: &Block) -> Range<usize>`, then `for k in rows(b)`). As a value it is a `copy` `Range<T>`, which is not itself an iterator: `r.iter()` makes one, with std's adapters and consumers (`map`, `filter`, `step_by`, `sum`, `max`, …; §12), so a stepped loop is `for i in (a..b).iter().step_by(k)`. An iterator's method called on the range itself, `(a..b).step_by(k)`, is `S-Cap`, whose fix writes the `iter()` (Rust's `Range: Iterator` is the regret RFC 3550 fixes). Inside an index, `lo..hi` selects a view (§3.7).

```weir
fn main() -> Int with Panic {
    let r = 1..5;
    let evens = r.iter().filter(|x| *x % 2 == 0).sum();
    let count = (1..=4).iter().count();
    let top_odd = r.iter().filter(|x| *x % 2 == 1).max() ?? 0;
    evens +% count.wrap::<Int>() +% top_odd
}

//> outcome: value 13
//> trace:
```

### 3.10 `new`

```ebnf
new = "new" [ "[" name "]" ] path [ inits | "(" expr,* ")" ] ;    (* `inits`: a literal's braces, §5.2 *)
```

`new S { … }`, `new V(…)` and `new V { … }` build a struct or an enum variant directly in a fresh allocation and give a `Box` of it. `Box::new(e)` does the same for any value. Both allocate through the `Alloc` capability in scope, in the region it serves; `new[c] …` names the capability. A box is freed where its owner goes out of scope, which uses the same capability: an `Alloc` also frees.

```weir
struct Point {
    x: Int,
    y: Int,
}

fn main() -> Int with Alloc {
    let p = new Point { x: 3, y: 4 };
    let o = new Some(5);
    let n = Box::new(6);
    let inner = *o ?? 0;
    p.x +% p.y +% inner +% *n
}

//> outcome: value 18
//> trace:
```

### 3.11 `destroy`, `discard` and `forget`

A value that owns something (a box, a struct with a `drop` block, §5.6) is destroyed where its scope ends, in reverse order of declaration, and on every early exit; you rarely write it. Assigning over a place, a local, a field, `*p` or an element, destroys the value it held, once the new one is computed; the first assignment to a `let x: T;` destroys nothing. What destroying takes, `Free` for a box, comes from the row of the function the drop is in. `destroy x` does it earlier, and `destroy x.f` for one field where a field may be moved out alone (`self.f` in a handler's `finally` or a `drop` block), never an element: assign over it, or `remove` it from its `Buf`. `discard x` consumes a `linear` value (§5.2) without running anything: it is how the functions that finish a linear value end. Only the module declaring a linear type may discard its values, since the obligation is that module's: elsewhere you call one of its consuming methods (`w.close()` for a `std::fs` `Writer`). Outside that module a `discard` that would abandon a value of the type, held directly or inside a tuple, an `Option`, a field or a payload, is an error, as is one of a value whose type is a parameter `T: linear`, which may be any module's type; so is a pattern taking apart, by value, a linear struct with a private field, whose `..` would drop that field. `forget x` gives up a value of a `forget` type. A struct with a `drop` block gives up what it owns the same way, in its own module only: a by-value pattern moving a field out of it (`let Socket { fd } = self;`) takes it apart and runs no `drop` block, each field then an owned value of its own, so `Socket::into_fd` hands its descriptor on unclosed and `Socket::close` answers the close's error. Such a pattern binds every field that is not `copy` by name, and outside the module it is ``S-Match``, which names the type's methods taking `self`. A struct that also holds a raw pointer (`Ptr`) is taken apart only inside `unsafe`, even in its module (`W-Move`): its `drop` block alone destroys what its storage holds, and inside `unsafe` that is the code's to do.

```weir
struct Guard {
    name: Str,
} drop {
    event(self.name)
}

struct Ticket: linear {}

fn redeem(t: Ticket) {
    event("redeemed");
    discard t
}

fn main() {
    let a = Guard { name: "a dropped" };
    let _b = Guard { name: "b dropped" };
    let t = Ticket {};
    destroy a;
    redeem(t);
    event("end of main");
}

//> outcome: value ()
//> trace: a dropped, redeemed, end of main, b dropped
```

### 3.12 `on_abort`

```ebnf
guard = expr "on_abort" ( block | name ) ;
```

An operation whose control kind may abort (§6.2: a throw, a panic, a cancelled wait) leaves the code that performed it without finishing it. Values with destructors are destroyed on that path automatically. So is a `linear` value whose type names its canonical abort consumer with `#[on_abort = f]`: the type's author chose `f` as its cleanup, so on that path `f` consumes it, with the capabilities in scope where it may abort (`weir elaborate` shows each guard this adds, `e on_abort x`). A box of such a value is freed there too, so its function's row names `Free`. The attribute only covers aborts: every path that ends normally must still consume the value (R-Linear). Any other `linear` value has no cleanup the compiler may choose, so each expression that may abort while one is live needs a guard: `e on_abort { … }` runs the block only if `e` aborts, and the block must consume the value. A guard you write is the one that consumes the values it names there, in place of the canonical consumer. `e on_abort x` is short for calling `x`'s canonical consumer. Write the guard after `?` to cover the throw `?` performs: `parse(s)? on_abort { … }`. Without a guard the program is rejected: ``R-Edge: `risky` may abort, and linear value `seat: Seat` is live and unguarded``.
A canonical abort consumer may be region-generic: `std::sync`'s `fn release_permit<r>(p: Permit in r) with Tasks, Lock portable`, for a `Permit` holding a `&Semaphore`, is resolved at each guard from the `Tasks` and `Lock` in scope there.
A guard needs no `linear` value to guard: `park(w) on_abort { let _ = n.fetch_add(1, SeqCst); }` is plain cleanup, run with the capabilities in scope there when the wait is cancelled (a task parked when its executor's `stop()` cancels it).

```weir
#[on_abort = rollback]
struct Tx: linear {}

struct Seat: linear {}

fn rollback(tx: Tx) {
    event("rollback");
    discard tx
}

fn risky(fail: Bool) with Throw<Str> {
    if fail { throw("failed") }
}

handler Report for Throw<Str> {
    fn throw(m: Str) {
        event(m)
    }
}

fn run(fail: Bool) {
    with Report;
    let tx = Tx {};
    let seat = Seat {};
    risky(false) on_abort {
        event("release");
        discard seat
    };
    risky(fail) on_abort {
        event("release");
        discard seat
    };
    event("commit");
    discard tx;
    discard seat
}

fn main() {
    run(false);
    run(true);
}

//> outcome: value ()
//> trace: commit, release, rollback, failed
```

## 4. Statements and patterns

```ebnf
stmt = let | assign | with_head ";" | expr ";" | blocklike      (* `assign`: §3.2 *)
     | "const" ( NAME | "_" ) ":" ty "=" expr ";" ;             (* a `const` of the block (§5.10) *)
blocklike = if | match | loop | while | for | with | block ;    (* as a statement, needs no `;` *)
```

### 4.1 `let`

```ebnf
let = "let" ( name | pattern ) [ ":" ty ] "=" expr [ "else" block ] ";" ;
```

`let` declares a local, visible to the end of its block. Every local can be assigned again: there is no `let mut` (writing it is a syntax error that says so). The type is inferred from the initialiser and from how the local is used; an annotation is needed only where nothing fixes it. A later `let` of the same name shadows the earlier one; the shadowed value is not dropped there but lives to the end of its own block, where it is dropped after the values declared after it, as in Rust. A pattern on the left must match every value of the type (§4.2), unless an `else` follows.

```weir
struct Pair {
    a: Int,
    b: Int,
}

fn main() -> Int {
    let x = 1;
    x +%= 1;
    let x = x +% 10;
    let wide: u64 = 5;
    let Pair { a, b } = Pair { a: 100, b: 200 };
    let (lo, hi) = (a, b);
    x +% hi -% lo +% wide.wrap::<Int>()
}

//> outcome: value 117
//> trace:
```

`let pattern = e else { d };` takes a pattern that may not match. When `e` matches, the pattern's names are bound for the rest of the block, as a `let`'s are; when it does not, `d` runs, and `d` must diverge: leave by `return`, `break`, `continue`, a `raise` op (`throw(e)`, `panic(m)`) or a call of a function whose result is `!`, as its last expression or as a statement. The names are not in scope in `d`. A lone name is a pattern here as in a `match` arm: `let None = o else { … };` tests the variant. The statement and the rest of its block are `match e { pattern => { rest }, _ => { d } }`, so `e` is moved or borrowed as a `match` subject is, and what the pattern binds is dropped where the block ends.

```weir
enum Token {
    Number(Int),
    Word(Str),
}

fn double(t: Option<Token>) -> Int {
    let Some(Number(n)) = t else {
        event("not a number");
        return 0;
    };
    n *% 2
}

fn main() -> Int {
    double(Some(Number(21))) +% double(Some(Word("x"))) +% double(None)
}

//> outcome: value 42
//> trace: not a number, not a number
```

A pattern that may not match needs the `else`, and the `else` must leave:

```weir
fn main() -> Int {
    let o = Some(3);
    let Some(x) = o;
    let Some(y) = o else { 0 };
    x +% y
}

//> error[S-Match]: patterns not exhaustive
//>  --> main.weir:3:5
//>   |
//> 3 |     let Some(x) = o;
//>   |     ^^^^^^^^^^^^^^^^
//>   = `None` is not covered; the pattern of a `let`, a `for` or a parameter matches every value: for
//>     one that may not, write `let … else { … }` or `if let`
//>
//> error[S-Type]: the `else` block of a `let … else` must diverge, since the code after the `let` reads
//>                what its pattern binds
//>  --> main.weir:4:26
//>   |
//> 4 |     let Some(y) = o else { 0 };
//>   |                          ^^^^^
//>   = end it with `return`, `break`, `continue`, a `raise` op or a call of type `!`
```

### 4.2 Patterns

```ebnf
pattern = alt ( "|" alt )* ;
alt     = "_" | name                                         (* matches anything; a name binds it *)
        | lit | "true" | "false"                             (* a value *)
        | end ( "..=" | ".." ) end | end ".."                (* a range of values, or one open above *)
        | ( "..=" | ".." ) end                               (* a range open below *)
        | string | bstring                                   (* a `Str` equal to it; a `&[u8]` equal to it *)
        | name "@" alt                                       (* binds what `alt` matches *)
        | [ ( Name | "Self" ) "::" ] Name [ "(" pattern,* ")" ]   (* an enum variant; `Self::V` in its `impl`; or a tuple struct *)
        | "&" alt                                            (* a borrow; `alt` matches what it points to *)
        | ( Name | "Self" | ( Name | "Self" ) "::" Name ) "{" ( name [ ":" pattern ] ),* [ ".." ] "}"
                                                             (* a struct or a variant with named fields; `..` skips the rest *)
        | "(" pattern "," pattern,* ")" | "(" pattern ")"     (* a tuple; a pattern grouped *)
        | "[" ( pattern | rest | segment ),* "]" ;            (* one `rest` at most *)
rest    = [ name "@" ] ".." ;                                (* the elements between, `name` binding them as a view *)
segment = [ name "@" ] ".." "[" int "]" ;                    (* a fixed number of elements *)
lit     = [ "-" ] int | byte | char ;
end     = lit | path ;                                       (* a `const` *)
```

A pattern takes a value apart and binds its parts. In `let`, in a `for` head and wherever one pattern must match every value, only names, `_`, struct patterns, tuple patterns and array patterns are *irrefutable*; `let Some(x) = o;` is rejected because `None` is not covered. A pattern that may not match goes in a `match` arm, an `if let` (§3.4), a `while let` (§4.4) or a `let … else` (§4.1), or, binding nothing, after `is` (§3.1). A variant is written bare (`Some(x)`) or with its enum (`Shape::Dot`). Matching a value moves the parts it binds; matching a borrow (`match &v`, or a value whose type is a reference) binds borrows of the parts and leaves the value in place. The alternatives of `p | q` bind the same names at the same types, and may stand inside a payload: `Sym(Comma | Semi)`. `x @ p` binds `x` to the value `p` matches, as well as what `p` binds; by value, `x` and a binder inside `p` cannot both take a part that is not `copy` (bind by borrow instead).

A `const` in a pattern is its value [from Rust]: `LIMIT => …`, `Self::NONE | b' ' => …` and `n is http::OK` test and cover what the literal would, so two arms of one value are the unreachable-pattern warning. It is an integer, a `char`, a `Bool`, a `Str`, a `&[u8]`, or a struct, an enum, a tuple or an array of those (`const NEVER: Id = Id(5);`), and its initialiser is written out, of literals, operators over them and other such `const`s, since patterns are read before any code runs; one that calls a function, holds another type (a float), or holds a type whose `Eq` is not `DeriveEq`, is `S-Match`: test it in a guard (`x if x == LIMIT`). A name that is both a `const` in scope and a variant of the enum matched is `S-Name`: write the variant `Enum::V`. A `const` is a range's end too: `FIRST..=LAST`, `b'0'..=TOP`, `SPACE..`.

A variant whose fields have names (§5.3) is matched by them, as a struct is: `Rect { w, h }`, `Rect { w: 0, .. }`, `Shape::Rect { h: 1..=9, .. }`. A field the pattern leaves out needs the `..` (``S-Match: pattern `Rect { … }` does not name field `h`: name it or end the pattern with `..` ``), one the variant lacks is `S-Name`, and `Rect(w, h)` is `S-Match`, naming the form to write.

A tuple struct (§5.2) is matched as a variant is, `Meters(m)`, and is irrefutable. `&p` matches a borrow, `&T` or `&mut T`, and `p` the `T` it points to [from Rust]: each name `p` binds is the value at its position read through the borrow, a copy, so it must be `copy` (``S-Match`` otherwise: drop the `&` and bind the borrow). `Some(&x)` over the `Option<&Int>` that `get` answers binds an `Int`, `[&x]` over a `&[&Int]` too, `&Some(x)` over an `&Option<Int>` binds the `Int`, and `for &x in &xs` copies each element. `p` is a name, `_`, an integer or a `char`, a range of them (`Some(&b'x')`, `&(0..=5)`), or a variant, tuple or struct pattern (`&x`, `&&x`, `&_`, `&Some(x)`, `for &(k, v) in pairs.iter()`); a `Bool`, a string, an array or a slice under `&` is ``S-Match``: bind the borrow and test what it points to in the arm, `Some(b) if *b`. Without the `&`, a variant, tuple or struct pattern matches through a borrow as well, and its names are borrows: `Some((a, b))` over an `Option<&(Int, Int)>` binds two `&Int`. At a value that is no borrow `&p` is ``S-Type``, and so is the top of a `match &e`, whose patterns match `e` itself.

```weir
fn dot(a: &[Int], b: &[Int]) -> Int with Panic {
    let (i, s): (usize, Int) = (0, 0);
    while let (Some(&x), Some(&y)) = (a.get(i), b.get(i)) {
        s += x * y;
        i += 1;
    }
    s
}

fn main() -> Int with Panic {
    let xs = [1, 2, 3];
    let total = 0;
    for &x in &xs {
        total += x;
    }
    dot(&xs, &[4, 5, 6]) + total
}

//> outcome: value 38
//> trace:
```

```weir
struct Line {
    from: (Int, Int),
    to: (Int, Int),
}

fn main() -> Int {
    let l = Line { from: (1, 2), to: (30, 40) };
    let Line { from: (x0, _), to } = l;
    let (x1, y1) = to;
    let total = 0;
    for (i, v) in [5, 6].iter().enumerate() {
        total +%= i.wrap::<Int>() *% *v;
    }
    x0 +% x1 +% y1 +% total
}

//> outcome: value 77
//> trace:
```

An array pattern `[p, q, r]` matches an array of exactly as many elements [from Rust]; one of another length is an error naming both, and so is an array whose length is a `const` or whose elements are bytes, which are matched through a view (`match &b[..] { … }`). By value it copies each element it binds, so those elements must be `copy`: nothing moves an element out of an array, and to bind elements that are not `copy`, match a borrow (`let [a, b] = &arr;` binds references). A pattern on `&mut arr` reaches one element at most, since each element's `&mut` lends the whole array. A rest `..` among the elements stands for those the array's length leaves (`let [first, .., last] = arr;`); a rest binder over an array, `[a, rest @ ..]`, is an error in this version, whose message names the slice form, `match &arr[..]`.

```weir
struct Tag {
    v: Int,
}

fn sum3(a: [Int; 3]) -> Int {
    let [x, y, z] = a;
    x +% y +% z
}

fn main() -> Int {
    let none: [Int; 0] = [];
    let tags = [Tag { v: 4 }, Tag { v: 5 }];
    let [p, q] = &tags;
    let lead = match [1, 7] {
        [0, _] => 0,
        [_, n] => n,
    };
    sum3([1, 2, 3]) +% p.v +% q.v +% lead +% none.len().wrap::<Int>()
}

//> outcome: value 22
//> trace:
```

The same brackets match a slice view, `&[T]`, `&mut [T]` or a byte view `&[u8]`, by its length [from Rust: slice patterns, RFC 2359]: `[p, q]` matches a slice of exactly two elements, and with one rest, `[p, .., q]` or `[head, tail @ ..]`, one of at least as many elements as the pattern writes around the rest. A rest binder binds the elements between as a view of the same kind (`tail: &[T]`); an element binder borrows its element (`&T`, `&mut T` from a `&mut` view, as Rust's default binding does). An element of a byte view is tested with a literal (`b'*'`), a range or `_`; binding one binds a `&u8`, as at every slice and as `for x in b` yields (decision 14974). A byte-string literal at a byte view is the slice of its bytes, so `b"oct"` and `[b'o', b'c', b't']` are one pattern, and an arm one of them makes unreachable is reported whichever kind wrote it. A slice matches no other type: a `Buf<T>` or an array is matched through its view, `&v[..]`. Coverage counts lengths: `[]`, `[_]` and `[_, _, ..]` cover every slice, and an arm that misses some is ``S-Match: patterns not exhaustive: `[_, _]` is not covered``, naming the shortest length missed. The length a pattern tests is a fact in its arm (§3.7): after `[_, _, ..]` on a local `w`, `w[w.len() - 1]` needs no `Panic`. Rust regrets none of this; `rest @ ..` is RFC 2359's spelling, chosen because `rest..` would read as a range pattern open above.

```weir
fn kind(w: &[u8]) -> usize {
    match w {
        b"oct" => 8,
        [b'*', rest @ ..] => 100 +% rest.len(),
        [b'[', .., b']'] => 2,
        [] => 0,
        _ => 1,
    }
}

fn sum(xs: &[u32]) -> u32 {
    match xs {
        [head, tail @ ..] => *head +% sum(tail),
        [] => 0,
    }
}

fn ends(xs: &[u32]) -> u32 {
    match xs {
        [_, _, ..] => xs[0] +% xs[xs.len() - 1],
        [x] => *x,
        [] => 0,
    }
}

fn main() -> usize with Panic {
    let v: [u32; 3] = [1, 20, 300];
    kind(b"oct") + kind(b"*ab") + kind(b"[x]") + kind(b"") + kind(b"q") + (usize::try_from(sum(&v) + ends(&v)) ?? 0)
}

//> outcome: value 735
//> trace:
```

A *segment* `x @ ..[n]` among a slice pattern's elements, `n` an integer literal of at least 1, stands for the next `n` elements and binds `x` to them as a view of the slice's kind (`&[T]`, `&mut [T]`, `&[u8]`), not as an array [new]; `..[n]` alone skips them. Its elements count as `n` `_`s toward the length the pattern matches and its coverage, before or after a rest and with none: `let [tag @ ..[2], len @ ..[2], body @ ..] = packet else { return None };` matches every packet of at least four bytes, and `[a @ ..[2], .., z @ ..[3]]` every slice of at least five elements. Several segments of a `&mut` view are borrowed apart, each its own elements, beside the rest's view. The match proves the length it tests. A leading segment of a shared byte slice can justify a fixed-width read. A mutable byte segment or a generic slice segment may still need a length check on the new view: index it under a test (`if x.len() > 1`), take it apart with a slice pattern of its own, or compare it whole (`tag == b"ok"`). A segment binder over an array is refused (match a view, `&arr[..]`), as a count of 0 is, and a pattern's segments stand for 256 elements together at most (`S-Match`).

A `char` literal matches that character, alone or among alternatives; a `match` on a `char` compares scalar values, and one over many characters is a binary search, not a chain of tests. A range `a..=b` matches the integers, bytes or `char`s from `a` to `b` included, `a..b` those below `b`; both ends are literals of one kind, and a range holding no value is an error. One end may be left open [from Rust]: `a..` runs to the type's largest value, `..=b` and `..b` from its least, so the matched type must be known.

```weir
fn kind(c: char) -> Int {
    match c {
        'a' | 'e' | 'i' | 'o' | 'u' => 1,
        ' ' | '\t' | '\n' => 2,
        '0'..='9' => 3,
        _ => 0,
    }
}

fn main() -> Int {
    let first = Some('é');
    let accent = if let Some('é') = first { 100 } else { 0 };
    kind('e') +% kind('\t') +% kind('7') +% kind('z') +% accent
}

//> outcome: value 106
//> trace:
```

A string literal matches a `Str` equal to it and a byte-string literal a `&[u8]` equal to it [from Rust], alone, among alternatives or inside a variant, tuple or struct: the arms' literals are compared with `==`, in order, one comparison each until one is equal. No set of literals covers every string, so a `match` that tests one ends with `_` or a name (`` `_` is not covered `` otherwise). A literal of the other kind, or at any other type, is an error: a `String` or a `Buf<u8>` is matched through its bytes, `match s.as_bytes() { b"scan" => … }`, and a `&Str` as `*s`.

```weir
fn command(arg: &[u8]) -> Int {
    match arg {
        b"scan" => 1,
        b"loop" | b"spin" => 2,
        _ => 0,
    }
}

fn level(name: Option<Str>) -> Int {
    match name {
        Some("debug") => 3,
        Some("info") | None => 2,
        Some(_) => 1,
    }
}

fn main() -> Int {
    command(b"spin") *% 10 +% level(Some("debug"))
}

//> outcome: value 23
//> trace:
```

Through a borrow a pattern also reaches what a `Box` holds [from Swift's `indirect` enums; Rust's `match` stops at the box]: a variant, a struct, a tuple, an array or a literal at a position of type `Box<U>` matches the `U`, at any depth, and binds borrows of its parts. A name there binds the box, `&Box<U>`, which a call passes on as a `&U` (§3.3). A box matched by value is not reached into (``S-Match``: match on a borrow, or move the value out first with `Box::into_inner(b)`).

```weir
enum Expr {
    Num(Int),
    Neg(Box<Expr>),
    Add(Box<Expr>, Box<Expr>),
}

fn eval(e: &Expr) -> Int {
    match e {
        Num(n) => *n,
        Neg(Neg(inner)) => eval(inner),
        Neg(inner) => 0 -% eval(inner),
        Add(Num(0), b) => eval(b),
        Add(a, b) => eval(a) +% eval(b),
    }
}

fn main() -> Int with Alloc {
    eval(&Expr::Add(new Expr::Num(0), new Expr::Neg(new Expr::Neg(new Expr::Num(42)))))
}

//> outcome: value 42
//> trace:
```

### 4.3 `match` and exhaustiveness

```ebnf
match = "match" expr "{" arm* "}" ;
arm   = pattern [ "if" expr ] "=>" expr "," ;    (* optional after a block, and after the last arm *)
```

An arm whose body is a block, an `if`, a `match` or another form that ends in `}` needs no comma after it, as in Rust, and `weir fmt` writes one. Such a body ends at its `}`, as a statement does: `.` and `?` go on with it, and an operator needs parentheses, `(if c { a } else { b }) + 1`.

`match` tries its arms in order and evaluates the first whose pattern matches and whose guard, if it has one, is `true`; when a guard is `false` the arms after it are tried. The arms must cover every value: leaving `Some(false)` out of a match on an `Option<Bool>` is ``S-Match: patterns not exhaustive: `Some(false)` is not covered``. An arm no value can reach (a second `false =>`, a `_` after arms for every variant) is a warning, `warning[S-Match]: unreachable pattern: earlier arms match everything it does`, as in Rust: the program is still accepted and runs as without the arm, and the arm's code is still checked, so an error in it is reported. A guarded arm covers nothing, since its guard may be `false`. Integers and `char`s are covered by intervals: `0..=127` and `128..=255` cover a `u8` with no `_`, and where the arms leave a gap the message names its least value, as `` `128` is not covered `` for a `u8` with arms `0..=127` and `129..=255`, or `` `'\0'` is not covered `` for `char` arms `'a'` and `'b'`.

A guard is an ordinary `Bool` expression whose effects are its function's. Inside it each binder is a shared borrow of its part (`&T`), or its value when the part is `copy`; the part moves into the binder only in the arm taken, so a `linear` payload is consumed by that arm alone. By value, the scrutinee has been taken apart before any guard runs, so a guard cannot invalidate the match; under `match &v` the guard cannot write `v` while a binder borrows it (`R-Loan`).

An arm may rely on what its pattern and its guard tested, as the branch of an `if` relies on its condition (§3.7). By value, a `copy` binder is one local in the guard and the arm, so after `Some(i) if i < v.len()` the arm's `v[i]` needs no `Panic`; a range's ends hold of the value it matched and of a binder of it, so `0..=9 => table[d]` indexes a 10-element array, and an arm after `10.. =>` knows its value is below 10. Facts name integer locals and fields, not what a reference points to: under `match &o`, a guard `*i < v.len()` proves nothing about `v[*i]`; match by value to index by a guarded binder.

```weir
fn at(v: &[Int], o: Option<usize>) -> Int {
    match o {
        Some(i) if i < v.len() => v[i],
        _ => 0,
    }
}

fn square(d: usize) -> Int {
    let squares = [0, 1, 4, 9, 16, 25, 36, 49, 64, 81];
    match d {
        10.. => -1,
        k => squares[k],
    }
}

fn main() -> Int {
    let xs = [4, 5, 6];
    at(&xs[..], Some(2)) +% at(&xs[..], Some(3)) +% square(7) +% square(12)
}

//> outcome: value 54
//> trace:
```

```weir
enum Token {
    Number(Int),
    Plus,
    Minus,
    Paren(Bool),
}

fn weight(t: &Token) -> Int {
    match t {
        Number(0) => 0,
        Number(n) if *n < 0 => -1,
        Number(_) => 1,
        Plus | Minus => 10,
        Token::Paren(true) => 20,
        Paren(false) => 21,
    }
}

fn main() -> Int {
    let b = match 7u8 {
        b'0' => 0,
        0..=3 => 1,
        4..=255 => 2,
    };
    let minus = Minus;
    weight(&Number(5)) +% weight(&minus) +% b
}

//> outcome: value 13
//> trace:
```

### 4.4 Loops, labels, `break`, `continue` and `return`

```ebnf
loop  = [ label ":" ] "loop" block ;
while = [ label ":" ] "while" cond block ;                      (* `cond`: §3 *)
for   = [ label ":" ] "for" ( ( name | pattern ) "in" expr [ ( ".." | "..=" ) expr ] | input "," input ( "," input )* ) block ;
input = ( name | pattern ) "in" expr [ ".." ] ;
label = "'" name ;
```

`loop` repeats until a `break`; `break v` makes `v` the value of the `loop` expression. `while c { … }` tests before each round. `while let pattern = e { … }` evaluates `e` before each round, runs the block with the pattern's names bound while `e` matches (and, in a chain `let pattern = e && c`, §3.4, while every test holds), and ends the loop the first time it does not: it is `loop { match e { pattern => { … }, _ => break } }`, so `e` is a `match` subject as an `if let`'s is (§3.4), and `break`, `continue` and a label mean this loop. `for` has three forms: over an integer range (`for i in a..b`, `a..=b`), where the checker knows `i` lies in the range, so `v[i]` under `for i in 0..v.len()` needs no `Panic`; over a borrow of a collection (`for x in &v`, `for x in &mut v`), where `x` is a reference to each element, counted over its indices, so `realtime` code may write it: a `Buf`, a slice, an array, and any type with `len()` and `get(i)`/`get_mut(i)` taking a `usize`, such as `Deque`; and over any iterator or cursor (`for x in it`), which pulls each item. A borrow of a collection with no indices is pulled through its own `iter()` (`iter_mut()`), as in Rust: `for (k, v) in &m` pulls a `HashMap`'s `m.iter()` and `for (k, v) in &mut m` its `m.iter_mut()`, and likewise for `BTreeMap`, `HashSet`, `BTreeSet`, `BinaryHeap` and any type with an inherent `iter(&self)`; the loop borrows the collection as the `iter()` loop does, so its body reads it and does not change it. `for x in &e` over a type with neither form is an error naming the type. An array value of `copy` elements is iterated by value, as in Rust 2021: `for k in [1, 2]` and `for x in a` give each element, the array copied once at entry, so the body may write `a`; over an array of other elements `for x in a` is an error naming `&a` and `&mut a`, since nothing moves an element out of an array, and so is one whose element type is not yet known at the loop (`let a = [None, None];` written to only after it), which says to write the array's type. `for c in s.chunks_exact(n)` gives each whole chunk of `n` elements of a `Buf`, slice or array, leaving the last `len % n`: a positive literal `n` makes `n <= c.len()` a fact in the body, and any other `usize` expression `n` is a `panic` when it is 0 in a function with `Panic`, and must be proved above 0 without one. `continue` starts the next round. A label names a loop so that `break 'l` and `continue 'l` reach it from an inner one. `return e` leaves the enclosing function or closure with `e`; a function's last expression is its result, so `return` is for early exits. Every owned local is destroyed on the way out of a loop or function, as at the end of its scope.

A lockstep `for` runs several sources in one counted loop: `for x in a, y in b, z in &mut out { … }` binds the elements at one index of each borrow of a `Buf`, a slice or an array, and a clause `i in 0..` (or `lo..`, with no end) binds that index (one range with an end stands beside such clauses alone, `for i in 0..n, id in first..`), in the integer type of `lo` (`i in 0u32..` a `u32`; `usize` with no suffix): a type narrower than `usize` halts where the counter leaves it, so it needs `Panic`; each source is evaluated once, left to right, and held for the whole loop. Its sources' lengths must be equal, never cut to the shortest: in a function with `Panic` the loop tests them first and halts when they differ; without `Panic` a fact must prove them equal (`requires a.len() == b.len()`, or a guard such as `if a.len() != b.len() { return None }`), or arrays have one written length. One source may instead be an iterator, or anything a `for` pulls, with counters beside it: `for tok in lexer, i in 0.. { … }` counts what it pulls. Two iterators are `for (x, y) in a.zip(b)`, which stops at the shorter.

A borrowed range can go directly in a loop header. `for x in &mut buf[lo..hi]` takes the view once, as if it were bound just before the loop. The same holds in `for i in 0.., x in &bytes[start..]`: the counter starts at zero even when `start` is nonzero. Changing a bound or a row index in the body does not change the source. Bounds on the slice itself still have to be proved or checked.

`for x in it` asks only that `it` have a `next` method answering an `Option`. `std::iter`'s `Iterator`s do (a byte view's `b.split(sep)` and `b.lines()`, `std::bytes`, among them: their views borrow `b`, not the iterator, so they live side by side), and so do the lending cursors of `std::lend`, whose items borrow the cursor: `v.iter_mut()` on a `Buf`, a slice or an array lends `&mut` borrows of its elements (`LendMut`), `v.chunks_mut(n)` and `v.chunks_exact_mut(n)` views of `n` of them (`LendSliceMut`), `d.iter_mut()` on a `Deque` its elements too, and `m.iter_mut()` on a `HashMap` its entries as `(&K, &mut V)` pairs, each good until the next is pulled, so `for (k, v) in &mut m { *v = *v +% *k }` changes a map's values in place. The `LendMut` cursors' adapters (the `Deque`'s too, since decision 6932; not yet the `HashMap`'s, whose `next` is inherent) keep that order: `filter(p)` and `take(n)` lend on, `map(f)` makes a value of each item and is an `Iterator`, so `v.iter_mut().filter(|x| 0 < *x).take(3usize).map(|x| *x).sum()` reads as in Rust, and `for_each(f)` visits each. An item cannot be kept past the next pull, so there is no `collect`, `last` or `max` of the items themselves: `map` them to values first. A cursor's pull loop is not `realtime`: `for x in &mut v` is the same visit, counted. `HashMap` and `Deque` also take a callback, `m.for_each_mut(|k, v| …)` and `d.for_each_mut(|x| …)`.

```weir
fn first_big(grid: &[[Int; 3]; 2]) -> Int {
    'rows: for r in 0..2 {
        for c in 0..3 {
            if grid[r][c] % 2 == 0 {
                continue 'rows;
            }
            if grid[r][c] > 4 {
                return grid[r][c];
            }
        }
    }
    0
}

fn main() -> Int {
    let grid = [[1, 2, 3], [5, 7, 9]];
    let n = 0;
    while n < 3 {
        n +%= 1;
    }
    let found = loop {
        n +%= 1;
        if n > 5 {
            break n *% 100;
        }
    };
    for x in &mut grid[0] {
        *x *%= 10;
    }
    found +% first_big(&grid) +% grid[0][2]
}

//> outcome: value 635
//> trace:
```

```weir
use std::buf::{Buf};

fn main() -> Int with Alloc {
    let stack: Buf<Int> = Buf::new();
    stack.push(1);
    stack.push(2);
    stack.push(3);
    let sum = 0;
    while let Some(top) = stack.pop() {
        if top == 2 {
            continue;
        }
        sum = sum *% 10 +% top;
    }
    sum
}

//> outcome: value 31
//> trace:
```

## 5. Items

```ebnf
file = use* item* ;
item = attr* [ "pub" ] ( fn | export | struct | enum | impl | trait | const | effect | handler | limit | named | extern | static ) ;
attr = "#[" ( "test" | "on_abort" "=" name | "thread_local" ) "]" | hint ;   (* §5.10; each kind once *)
hint = "#[" "inline" [ "(" ( "always" | "never" ) ")" ] "]" ;   (* before a `fn`, a method or a clause (§5.10) *)
```

Items may appear in any order and refer to each other freely. `pub` makes an item visible to other modules (§8). `effect`, `handler` and `bound` are §6; `use` is §8; `extern "C" fn` declares a C function and is taught in the tutorial's lesson 19. `extern "C" fn f(…) -> T link "sym" { model }` is a **linked extern**: `weir build` calls the C symbol `sym` (libc and libm are linked; another library by `weir build --link-lib <name>`), and `weir check`, `weir run`, `weir explore` and the playground judge and run the block as its model. It is pure: `link` declares its row `{}`, a trust assertion (so `unsafe` in a package module, S-Unsafe), and it takes integers, floats, `Bool`, `Str` (`const char *`), `&`/`&mut`/`Ptr<T>` of integers, floats, `[u8; N]`, an `Atomic` of a number, and arrays and structs of those or such pointers, an `Option` of such a pointer (C's null for `None`), and views `&[T]` of the same, which C receives as two arguments, the address then the length; it returns an integer, a float, `Bool`, `()`, `!`, a `Ptr<T> in foreign` or an `Option` of one (`None` for null) (W-Link). `weir bind` writes such externs from C headers and checks committed ones against them (docs/commands.md).

A linked extern that declares a non-empty row before `link`, `extern "C" fn c_close(fd: i32) -> i32 with {block} link "close";`, has **authority**: it ends in `;`, with no model of its own, and only the clauses of a `link` handler call it (W-Link). Such a C library is a **foreign effect**, an ordinary `effect` whose `handler …: link for E` calls the externs and whose `handler …: model for E` simulates them (§6.3). `main` names the effect in its row as it names `Alloc`, and the root supplies it: `weir build` installs the `link` handler, `weir run`, `weir explore` and the playground the `model` (a `main` whose effect has no model ends `inconclusive`). No `with` of yours installs a `link` handler, and the root supplies the effect to `main` and to an export, never to a test; any other handler of the effect, the model as a mock included, is installed as any handler is. The last section of the tutorial's lesson 19 builds one.

An **export** goes the other way (W-Export): `export "C" fn total(v: &[Int]) -> Int with Alloc link "sum_of" { … }` is an ordinary function that C also calls, by the symbol its `link` names or by its own name. It takes no type parameters, the values C holds (numbers, `Bool`, pointers to the storage above and views of it; no `Str`, whose UTF-8 C cannot promise), and only the effects the root can supply on any thread with nothing to catch an abort: `Alloc`, `Free`, `Panic`, `Fatal`, `Process`, `Stdout`, `Stderr`, `Cpu`, and foreign effects whose `link` handler is `shared`. `std::raw`'s `fn_addr(total)` is the address of an export or a linked extern, for a C function that takes a callback, and `extern "C" fn call(run: Ptr<u8> in foreign, n: Int) -> Int with {block} link *run;` calls the C function at one: its first parameter, which is not passed.

A **static** is storage that no call owns (W-Static): `static HITS: Atomic<u64>;` is the process's, `#[thread_local] static MINE: Mine;` each thread's. It has no initialiser and starts as zeros, so its type is one whose zeros are a value: numbers, `Bool`, `char`, a `Ptr` (null), an `Atomic`, arrays and structs of these, and an enum whose first variant is empty. An `Option` is refused, since its zeros are `Some`; `enum Held { Nothing, Device(Sim) }` says "not made yet". Its name is its address, a `Ptr<T> in foreign`, and only `unsafe` code reads or writes through that:

```weir
use std::raw::{ptr_ref};

static HITS: Atomic<u64>;

fn hit() -> u64 {
    // SAFETY: `HITS` is an `Atomic`, only ever borrowed shared.
    let hits = unsafe { ptr_ref(HITS) };
    hits.fetch_add(1, SeqCst)
}

fn main() -> u64 {
    hit();
    hit()
}

//> outcome: value 1
//> trace:
```

No row says that two calls of `hit` share something, which is why each access is an `unsafe` block's to answer for: state with an owner belongs in a handler (§6.3). `link "sym"` gives a static a C name, and `extern static NAME: T link "sym";` names one C defines.

An **`unsafe fn`** asks something of its caller that no rule checks, and says what in its comment; a call of it is written inside `unsafe` (R-UnsafeScope). Its body is ordinary code: a raw operation in it takes a block of its own.

```weir
use std::raw::{alloc_raw, free_raw, ptr_offset, ptr_read, ptr_write};

/// The `i`th of the slots from `p` on, which the caller promises there is and holds a value.
unsafe fn nth(p: Ptr<Int>, i: usize) -> Int {
    // SAFETY: the caller's promise.
    unsafe { ptr_read(ptr_offset(p, i)) }
}

fn main() -> Int with Alloc {
    // SAFETY: one slot, written before it is read and freed once.
    unsafe {
        let p = alloc_raw::<Int>(1);
        ptr_write(p, 7);
        let n = nth(p, 0);
        free_raw(p, 1);
        n
    }
}

//> outcome: value 7
//> trace:
```

### 5.1 Functions

```ebnf
fn    = "fn" name [ tparams ] "(" param,* ")" [ "->" ty ] [ "within" bexpr ] [ row ] [ requires ] [ ensures ] [ where ] block ;
param = ( name | pattern ) ":" ty ;    (* a pattern that matches every value, as a `let`'s: `(a, b): (Int, Int)`, `&c: &Int` *)
requires = "requires" fact ( ( "," | "&&" ) fact )* ;
ensures  = "ensures" efact ( "," efact )* ;    (* facts naming `result`, or a guard's names *)
efact = [ Name "(" pattern ")" "=>" ] fact ( "&&" fact )* ;    (* `Some((i, j)) =>`: of the payload of a `Some` result *)
fact  = term cmp term ( cmp term )* | term "in" term ( ".." | "..=" ) term ;    (* a chain runs one way (§3.1); `i in 0..n` is `0 <= i` and `i < n` *)
cmp   = "<" | "<=" | ">" | ">=" | "==" | "!=" ;
term  = expr ;    (* at `+`'s precedence: a parameter's path (`v.len()`, `p.0`) plus or minus constants *)
```

A function without `-> T` returns `Unit`. Its row (§5.4) lists the effects its body may perform, and nothing else is available to it: a function with no row computes and does nothing else. A `requires` clause states facts about the parameters that every caller must establish and the body may rely on, which is how a function indexes without `Panic`. A call shows them where its arguments begin, before it borrows any of them, so `if 4 <= v.len() { f(&mut v, &mut s) }` establishes `requires v.len() >= 4`. An argument that assigns, makes a closure or calls a function that writes is evaluated before those after it, as a `let` before the call would be: the facts are read where the later arguments begin, and name only those and constants, so `if 0 < k { for i in xs.iter().map(f).step_by(k) { … } }` establishes `step_by`'s `0 < k` after its receiver, unless the receiver writes `k`. The program starts at `fn main`, which takes no parameters (§9.4).

A term is a parameter's path plus and minus constants, or constants alone: `i + N <= v.len()`, `result <= b.len() - HEADER`, `n <= N * 2`, `i < WPS.len() - 1`, `k < size_of::<T>()`. The path reads a parameter (`self`, and in `ensures` `result` and a guard's names) through fields, `p.0` included, and a last `.len()`. Each other operand of the term's `+` and `-`, parentheses or not, is a constant of its own, read as written: a `const` by its path (`N`, `m::N`), or any expression a `const` initialiser may be, of an integer type, read at module scope, so it may name `const`s and the module's types but not a parameter: `a * N` and `N - i` are `S-Name` at the parameter, and `1.5 * 2.0` is `S-Type`. The operands sum as integers, so `j < A + i - B` means `j < i + (A - B)` even where `A - B` would be negative, while `(A - B) * 2` is evaluated in its own type. `a && b` is `a, b`. `weir interface` writes each constant as its value.

A trait impl's method takes no `requires` (`S-Parse`): it is a clause of the trait's effect, which version 1 gives no entry facts, so no caller would be held to them. State the precondition on a function or an inherent method the method calls, or check it in the body under `Panic`.

```weir
fn nth(xs: &[Int], i: usize) -> Int requires i < xs.len() {
    xs[i]
}

fn main() -> Int {
    let xs = [4, 5, 6];
    let view = &xs[..];
    if view.len() > 2 { nth(view, 2) } else { 0 }
}

//> outcome: value 6
//> trace:
```

An `ensures` clause states facts about the result, written as `requires` atoms over the parameters and `result` (the result, or a field path of a struct result: `result.hi`, the length of a view or a `Str` among them: `result.len() == n`); each atom names `result`. Every return of the body must establish them from the values the caller passed, and every call may assume them of its result, so a call stands as an index that its own result fact bounds (rule R-EnsureFact). A call shows them only when evaluating its arguments writes nothing. An atom speaks of the values the call was handed: where the call writes a field the atom names (`v.len` of a `v: &mut V`), it still bounds the result by that field's value before the call, and says nothing of its new value. An effect op and a trait method without a body may declare `ensures` too: each handler's clause, and each impl's method, must establish them at its returns, and each perform or call through the trait assumes them (`fn write(b: &[u8]) -> Result<usize, ErrorKind> ensures Ok(n) => n <= b.len;`, `std::io::Write`). A trait impl's method takes none of its own.

```weir
fn upto(keys: &[u64; 31], k: u64) -> usize ensures result <= 31 {
    let c: usize = 0;
    for i in 0..31usize {
        if keys[i] <= k { c +%= 1 };
    }
    if c <= 31 { c } else { 31 }
}

fn main() -> u32 {
    let keys = [5u64; 31];
    let kids = [7u32; 32];
    kids[upto(&keys, 9)]
}

//> outcome: value 7
//> trace:
```

A fact after a guard `V(x) =>` speaks of the payload of a result of variant `V`, named `x` (`ensures Some(i) => i < b.len()`, `ensures Ok(n) => n <= b.len()`). A return of `V(e)` must establish it of `e` and a return of another variant owes nothing; a returned call establishes it only from its callee's own facts of `V`, and returning any other value is `R-EnsureFact`. A caller assumes it only where the payload is bound: a `match` arm `V(x) =>`, `if let`, `while let` or `let … else` of the call, or of a local holding the call's result that nothing has written since, and the value of `call?`.

```weir
fn find(b: &[u8], c: u8) -> Option<usize> ensures Some(i) => i < b.len {
    for i in 0..b.len() {
        if b[i] == c { return Some(i) };
    }
    None
}

fn main() -> u8 {
    let b = b"weir";
    if let Some(i) = find(b, b'i') { b[i] } else { 0 }
}

//> outcome: value 105
//> trace:
```

The guard's payload may be destructured by a pattern as a `let` destructures it, against the payload's type: names, `_`, `x @ p`, tuples and struct patterns, nested, with `..`; a pattern that may not match is `S-Match`, one of another type `S-Type`, a name bound twice `S-Match`. It scopes the `&&` chain after it; each name stands for its part of the payload, read alone an integer (`S-Type` otherwise), and none may be a parameter or `result` (`W-Name`). A variant of more than one payload takes no guard (`S-Type`).

```weir
const WPS: &[u8] = b"roygbv";
const HEADER: usize = 2;

fn col_to_idx(c: u8) -> Option<usize> ensures Some(i) => i < WPS.len() {
    match c {
        b'r' => Some(0),
        b'o' => Some(1),
        b'y' => Some(2),
        b'g' => Some(3),
        b'b' => Some(4),
        b'v' => Some(5),
        _ => None,
    }
}

fn split(k: usize) -> Option<(usize, usize)> ensures Some((lo, hi)) => lo < hi && hi < HEADER * 3 {
    if k < 5 { Some((k, 5)) } else { None }
}

fn main() -> u8 {
    let t = [10u8, 11, 12, 13, 14, 15];
    let c = match col_to_idx(b'g') {
        Some(i) => WPS[i],
        None => 0,
    };
    match split(1) {
        Some((_, hi)) => c +% t[hi],
        None => c,
    }
}

//> outcome: value 118
//> trace:
```

A private function's facts are written as a `pub` one's are: nothing infers them. A body that needs a fact of its parameters' values, an index below a parameter's length or a nonzero divisor, is `R-EntryFact` or `R-OverflowFact` at that site, and the diagnostic offers the `requires` to write on the function, after which its callers establish it; a call assumes of a result only the callee's written `ensures`.

A *hole* `?name` stands for an expression not written yet. The program is refused (`W-Hole`), its notes giving the type expected there and what is in scope, and the rest of it is checked: `fn plan(xs: &Buf<Int>) -> Buf<Int> with Alloc, Panic { ?plan }` declares a function whose callers check before it has a body, and its row counts as used.

### 5.2 Structs and destruction kinds

```ebnf
struct = [ "#[" "on_abort" "=" name "]" ] "struct" Name [ tparams ] [ ":" sattr+ ] [ "invariant" fact ( "," fact )* ]
         "{" ( [ "pub" ] name ":" ty [ "=" expr ] ),* "}" [ "drop" [ "within" bexpr ] [ row ] block ]
       | [ "#[" "on_abort" "=" name "]" ] "struct" Name [ tparams ] "(" ( [ "pub" ] ty ),+ ")" [ ":" sattr+ ]
         ( ";" | "drop" [ "within" bexpr ] [ row ] block ) ;     (* a tuple struct *)
sattr  = "copy" | "forget" | "destruct" | "linear" | "fix" | "affine" | "align" "(" int ")" ;
literal = path inits ;
inits   = "{" ( name [ ":" expr ] ),* [ ".." expr ] "}" ;        (* no comma after `..e` *)
```

A struct is built with `Name { field: value, … }` (`field` alone means `field: field`) and read with `.field`. `Name { field: value, ..base }` takes the other fields from `base` (*struct update*, below). The attribute after `:` is its *destruction kind*, which says what may happen to a value when it is no longer used:

| kind | a value | at the end of its scope |
|---|---|---|
| *(none written)* | moves when passed or assigned (using it afterwards is `W-Move`); has one owner; its own module may take it apart (`let S { f } = s;`), which runs no `drop` block and hands each field on (§3.11) | destroyed for you: its `drop` block runs, then its fields are destroyed |
| `: copy` | is copied when passed or assigned; every field must be `copy` | nothing to do |
| `: forget` | moves; destroying it needs no code and no capability, so `forget x` may give it up anywhere | nothing to do |
| `: linear` | moves; must be consumed explicitly on every path, aborts included (§3.11, §3.12) | an error if still held: ``R-Linear: linear value `t: Token` is not consumed before its scope ends`` |

`fix` marks a type whose values may not move once placed, `affine` one that may not go to another thread, and `align(N)` raises the type's alignment to `N` bytes. An `invariant` states a fact about the fields that every write and literal must keep (rule R-Invariant) and every reader may assume.

```weir
struct Span: copy invariant lo <= hi {
    lo: usize,
    hi: usize,
}

struct Name {
    text: Box<Int>,
}

struct Token: linear {
    id: Int,
}

fn spend(t: Token) -> Int {
    let id = t.id;
    discard t;
    id
}

fn width(s: Span) -> usize {
    s.hi - s.lo
}

fn main() -> Int with Alloc {
    let a = Span { lo: 2, hi: 5 };
    let b = a;
    let n = Name { text: Box::new(7) };
    let m = n;
    width(a).wrap::<Int>() +% width(b).wrap::<Int>() +% *m.text +% spend(Token { id: 100 })
}

//> outcome: value 113
//> trace:
```

A *tuple struct* names its fields by position [from Rust]: `struct Meters(pub f64): copy;` declares one field, its attributes after the fields. It is built `Meters(1.5)` (`Self(…)` in its `impl`), its fields are read and written `m.0`, `m.1`, and it is matched `Meters(x)` in any pattern. Each field is `pub` or not on its own, and outside its module only a struct whose fields are all `pub` is built or matched whole. Named as a value, `Meters` is the function that builds one (`Self` in its `impl`), so `xs.map(Meters)` wraps each element; `Meters::new` is no constructor, and calling it says to write `Meters(…)`. Reflection names its fields `_0`, `_1`, … (`fields::<Meters>()`), a name no braced field can have, so a derive tells a positional field by it, as `std::debug::DeriveDebug` prints `Meters(1.5)`. A newtype costs nothing: `Meters` is laid out, passed and returned as its `f64`. Its fields have no names to write, so `Meters { _0: x }` and `m._0` are ``S-Parse``; a struct with an `invariant`, or with field defaults, names its fields.

```weir
struct Meters(pub f64): copy;
struct Pair<T: linear>(pub T, Int);

impl Meters {
    fn double(self) -> Meters {
        Self(self.0 * 2.0)
    }
}

fn main() -> Int with Panic {
    let m = Meters(1.25).double();
    let Pair(a, b) = Pair(40, 2);
    let n = Some(7.0).map(Meters);
    let seven = match n {
        Some(Meters(x)) if x == 7.0 => 7,
        _ => 0,
    };
    if m.0 == 2.5 { a + b + seven } else { 0 }
}

//> outcome: value 49
//> trace:
```

Defaults on fields apply to omitted fields of a literal. `DeriveDefault` instead calls each field type’s `default()`; it does not omit fields.

A field may declare a *default*, `name: ty = expr`, which a literal that does not give the field takes: below, `Options { port: 80 }` gives `port` the value written and every other field its default, and a struct whose every field has a default is built with `S {}`. A field the literal gives takes the value given, never the default. A field with no default is still given in every literal (``W-Arity: this `Options` literal does not give field `port` ``), and a field given twice or one the struct lacks is the error it always is. The default is a `const` (§5.10) of the field's type, so its expression is evaluated once, at compile time, in the struct's module: it may name that module's `const`s, types and functions, private ones included, whatever module the literal is in, and nothing of the literal's scope. Its type is one a `const` may have: a field holding an owner (`Box`, `String`), a borrow other than `Str` and `&[u8]`, or a type naming one of the struct's type parameters takes no default (a generic struct's other fields may have one). A literal using a default copies a frozen value, as any use of a `const` does: no code runs and nothing is allocated where the literal is. A default changes nothing about who may build the struct: a literal outside its module still needs every field `pub` (§5.5), defaulted ones included, and a literal whose defaults are filled in keeps the struct's `invariant` as every literal must (R-Invariant).

```weir
const ATTEMPTS: usize = 3;

struct Options {
    retries: usize = ATTEMPTS,
    verbose: Bool = false,
    name: Str = "job",
    port: u16,
}

fn main() -> Int {
    let a = Options { port: 80 };
    let b = Options { verbose: true, retries: 5, port: 8080 };
    event(a.name);
    if a.verbose || !b.verbose {
        return 0;
    }
    let ports = b.port.wrap::<Int>() -% a.port.wrap::<Int>();
    a.retries.wrap::<Int>() +% b.retries.wrap::<Int>() +% ports
}

//> outcome: value 8008
//> trace: job
```

*Struct update* [from Rust]: `S { f: a, ..base }` is a new `S` whose `f` is `a` and whose every other field is `base`'s, one with a default included. The fields given are evaluated first, as written, then `base`, which ends the literal, with no comma after it. `base` is an `S`, not a borrow of one: from a `b: &S` it is `..*b`. Its type arguments may differ from the new value's where no field taken names them: `Tagged { tag: true, ..t }` makes a `Tagged<Bool>` of a `Tagged<Int>`. It takes those fields as code written by hand would:

- where each of them is `copy` (and `S` is not `linear`), they are read, and a `base` that is a variable, a field, `*b` or an element `v[i]` stays usable;
- otherwise `base` is consumed, as `let S { g, h, .. } = base;` consumes it: the fields replaced are destroyed once the new value is made. A field that is not `copy` cannot leave a borrow, a box or another struct's field (`W-Move`, naming it), a `linear` field cannot be replaced unseen (`R-Linear`), and a struct with a `drop` block is taken apart only in its own module (`S-Match`), and there only where the fields replaced are `copy`.

An update writes every field, so a struct with a private field is updated only by the module declaring it, as it is built only there (``S-Name``), where Rust's first form let any module copy the private fields it did not name (RFC 736). A `base` that gives no field (each is given) is `S-Type`, as are a tuple struct and an enum's variant, whose value may be another variant's.

```weir
struct Opts {
    jobs: Int = 1,
    depth: Int = 8,
    name: Str,
}

struct Page {
    title: Str,
    body: Box<Int>,
    hits: Int,
}

fn deeper(o: &Opts) -> Opts {
    Opts { depth: o.depth +% 1, ..*o }
}

fn main() -> Int with Alloc {
    let base = Opts { name: "base" };
    let o = deeper(&Opts { jobs: 4, ..base });
    event(base.name);
    let page = Page { title: "draft", body: Box::new(7), hits: 0 };
    // `body` moves out of `page`, which is gone.
    let page = Page { title: "final", ..page };
    event(page.title);
    o.jobs *% 10 +% o.depth +% *page.body
}

//> outcome: value 56
//> trace: base, final
```

### 5.3 Enums

```ebnf
enum    = "enum" Name [ tparams ] [ ":" sattr+ ] "{" ( [ "from" ] Name [ payload ] ),* "}" ;
payload = "(" ty,* ")" | "{" ( name ":" ty [ "=" expr ] ),+ "}" ;
```

An enum is one of its variants, each with positional fields, named fields (`Rect { w: Int, h: Int }`, below) or none. A variant lives in its enum: `Expr::Num(2)` builds one and `Expr::Num(n)` matches one wherever `Expr` is in scope. Written bare, `Num(2)` works where the name is unambiguous: when nothing else in scope is named `Num` (a local, a function, a type, a `const`, a prelude name such as `Some`, `Ok` or `Unit`) and exactly one enum the module declares has a variant `Num`, or a `use` imports one by name (`use ast::{Num};`); failing those, exactly one enum a `use` imports by its name (`use ast::{Expr};`). So two enums may both have a `Unit` variant, `Ty::Unit` and `Expr::Unit`, and a variant may be named `Int` or `Ok`: such a variant is written qualified in an expression, a bare `Unit` keeping its built-in meaning (where a `Ty` is expected it is ``S-Type: `Unit` here is the built-in type `Unit`, but a `Ty` is expected, whose own variant `Unit` is written `Ty::Unit` ``, with that fix), and a bare name two enums share is ``S-Name: `Lit` names a variant of `Expr` and of `Ty`: write `Expr::Lit` or `Ty::Lit` ``. Your module's own `Guard` stays its own beside an imported enum that also has one. `match` takes a variant apart (§4.3). Enums take the destruction kinds of structs. A recursive enum holds itself through a `Box`.

In a pattern a bare name is first a variant of the enum matched, when it has one so named, whatever else carries the name: `match width { I8 => 1, U8 => 1 }` needs no `Width::` beside an `enum Rep { I8, Ptr }`, and `None =>` on an enum with its own `None` is that one. Only a name the enum lacks is looked up as an expression's is.

```weir
enum Expr {
    Num(Int),
    Add(Box<Expr>, Box<Expr>),
    Neg(Box<Expr>),
}

fn eval(e: &Expr) -> Int {
    match e {
        Num(n) => *n,
        Add(a, b) => eval(a) +% eval(b),
        Neg(a) => 0 -% eval(a),
    }
}

fn main() -> Int with Alloc {
    let e = Add(new Num(40), new Neg(new Num(-2)));
    eval(&e)
}

//> outcome: value 42
//> trace:
```

A variant with *named fields* [from Rust] is declared, built and matched as a struct is: `Rect { w: Int, h: Int }`, `Shape::Rect { h: 2, w }`, `Rect { w, .. }`. Its operands are evaluated as written, in whatever order. A field may have a default (§5.2), which a literal may leave out; every other field is given (`S-Type` naming the ones left out), and a field given twice or one the variant lacks is `S-Name`. Each variant is written in the form it was declared in: `Rect(1, 2)` is `S-Type` and names the braces. Its fields are as visible as the enum, so none takes `pub`, and there is no `v.w`: a value is one of several variants, so its fields are reached by matching it, and `..base` updates a struct, not a variant. Reflection sees the names, so a derived `Debug` writes `Rect { w: 1, h: 2 }` (§5.11).

```weir
enum Shape {
    Circle(Int),
    Rect { w: Int, h: Int = 1 },
    Text { at: (Int, Int), text: Str },
}

fn area(s: &Shape) -> Int {
    match s {
        Circle(r) => 3 *% *r *% *r,
        Rect { w, h } => *w *% *h,
        Text { text, .. } => text.len().wrap(),
    }
}

fn wide(s: &Shape) -> Bool {
    match s {
        Rect { w, h } if *w > *h => true,
        Text { at: (0, _), .. } => true,
        Circle(_) | Rect { .. } | Text { .. } => false,
    }
}

fn main() -> Int {
    let a = Shape::Rect { w: 6 };
    let b = Rect { h: 4, w: 3 };
    let c = Text { at: (0, 2), text: "hello" };
    if !wide(&a) || wide(&b) || !wide(&c) {
        return 0;
    }
    area(&a) +% area(&b) +% area(&c) +% area(&Circle(1))
}

//> outcome: value 26
//> trace:
```

`from` before a variant makes it a *conversion variant*: `?` on a `Result<T, X>` wraps the `X` by it where it returns from a function returning `Result<U, E>` of the enum `E`, and where it throws, no `Throw<X>` is in scope but a `Throw` of the enum is (§3.6). It has exactly one field (`from Disk(DiskError)`, or `from Disk { why: DiskError }`), whose type names none of the enum's type parameters, and no two conversion variants of one enum have the same field type. Otherwise it is an ordinary variant, built and matched as any. `from` is a word only there: a variant named `from` is still one.

An enum with type parameters declared `: copy` is `copy` exactly when its type arguments are: `std::error::Error<M: linear>: copy` makes `Error<Str>` copied, and `Error<String>` moved, so its second use is `W-Move`.

```weir
use std::result::{catch};

enum DiskError: copy {
    Closed,
}

enum AppError: copy {
    from Disk(DiskError),
    Usage(Int),
}

fn read(open: Bool) -> Result<Int, DiskError> {
    if open { Ok(5) } else { Err(Closed) }
}

fn run(open: Bool, args: Int) -> Int with Throw<AppError> {
    if args == 0 { throw(Usage(64)) }
    read(open)? +% args
}

fn code(r: Result<Int, AppError>) -> Int {
    match r {
        Ok(n) => n,
        Err(Disk(Closed)) => 74,
        Err(Usage(c)) => c,
    }
}

fn main() -> Int {
    let a = code(catch(|| run(true, 2)));
    let b = code(catch(|| run(false, 2)));
    let c = code(catch(|| run(true, 0)));
    let r: Result<Int, AppError> = catch(|| read(false)?);
    a *% 1000000 +% b *% 10000 +% c *% 100 +% code(r)
}

//> outcome: value 7746474
//> trace:
```

### 5.4 Rows: `with …`

```ebnf
row   = "with" ratom,* ;
ratom = [ "reserve" ] [ name ":" ] qname [ targs ] [ "in" region ] cattr*   (* a capability of an effect; `cattr`: §6.6; `qname`: §8.1 *)
      | ( Name | "Self" ) "::" Name                           (* an associated row, `F::E`, §5.8 *)
      | qname ;                                               (* a named row, or a bound, §6.7 *)
named = "row" Name "=" ratom,* ";" ;                          (* an item; at least one entry *)
```

A row is written after the result type of a function, method, closure type, handler or `drop` block. Each entry names an effect the body may perform, and is a hidden parameter: the caller passes a *capability* for it, the handler instance that answers the effect's operations, taken from its own row or from a `with` in force at the call (§6.4). Rows are never inferred: what a function may do is in its signature. Inside the body an operation is called by its name (`print("x")`), or through the capability, which is named after its effect (`Console.print("x")`) unless the row names it (`out: Console`); two entries for one effect need names. Performing an operation the row does not list is ``S-Cap: no capability in scope provides op `print` ``.

A row declares what the body uses, and nothing more: an entry the body never performs on, passes on or captures, and the signature does not need (a bound naming it, a trait's canonical handler), is ``R-UnusedCap``, whose fix deletes it, since every caller would otherwise have to supply it and every limit hold it. A `pub fn` that means to use an effect later writes `reserve E`: `pub fn fetch(id: Int) -> Int with Alloc, reserve Net`. Its `.iface` entry then carries what a use of `Net` could add, so the release that starts using it changes nothing its callers depend on (`weir interface --diff` reports it `Same`). Only a `pub fn` may reserve.

A row that a family of functions repeats takes a name: `row Device = Alloc {alloc: tail}, Bells;` is an item, private or `pub`, and `fn step(d: &mut Dev) with Device, Panic { … }` has its entries as if they were written there. A named row lists effects with their arguments and bounds, and other named rows; an entry two rows bring is one capability when both say it alike, and `S-Name` when they do not. It is a name for the entries and no effect: no handler answers it, and no limit lists it. `R-UnusedCap` still asks each function to use every entry, and its fix writes the ones the function does use in the name's place. `weir interface` prints the entries.

`F::E` stands for the row of a type parameter `F` whose trait declares `row E;` (§5.8): `fn apply<F: Fn(Int) -> Int>(f: F, x: Int) -> Int with F::E { f(x) }`. Calling `f` without it is ``S-Cap: no `F::E` capability in scope``. It takes attributes as a capability does, and they bind every capability of the row a call supplies: `with Tasks, F::E portable` lets a function hold the closure across a wait under an executor that may move the task to another thread, and a caller whose closure performs an effect of a handler that may not change threads is `R-Bound` at the call. A `row`, `inside` or op kinds there is `S-Name`: `F::E` is a row, not one capability.

```weir
effect Console {
    fn print(m: Str);
}

handler Loud for Console {
    fn print(m: Str) {
        event(m)
    }
}

handler Quiet for Console {
    fn print(_) {
        ()
    }
}

fn greet() with Console {
    print("hello");
    Console.print("again");
}

fn both() with out: Console, log: Console {
    out.print("to out");
    log.print("to log");
}

fn main() {
    with Loud { greet() };
    with a = Loud;
    with b = Quiet;
    both[a, b]()
}

//> outcome: value ()
//> trace: hello, again, to out
```

### 5.5 Field privacy

A struct's field is private to the module that declares the struct unless it is written `pub`. Another module can neither read nor write a private field, nor build the struct with a literal, even when every private field has a default (§5.2): it goes through the struct's `pub` methods. Reading `a.balance` below would be ``S-Name: field `balance` of `Account` is private to module `account`; its accessor is the method `balance()` ``. A pattern there names only `pub` fields and ends with `..`. Variants' fields are as visible as their enum.

```weir account.weir
pub struct Account {
    pub owner: Str,
    balance: Int,
}

impl Account {
    pub fn open(owner: Str) -> Account {
        Account { owner, balance: 0 }
    }

    pub fn balance(&self) -> Int {
        self.balance
    }
}
```

```weir
use account::{Account};

fn main() -> Int {
    let a = Account::open("ada");
    event(a.owner);
    a.balance()
}

//> outcome: value 0
//> trace: ada
```

### 5.6 `drop` blocks

A `drop` block after a struct's fields is its destructor: it runs when a value is destroyed, with `self` naming the value, before the fields are destroyed in the order they are declared (a tuple's and an array's elements first to last). That is at the end of the owner's scope, on `destroy`, and when an abort unwinds through the scope. A drop block that performs effects declares a row, `drop with Log { … }`, and the value can then be destroyed only where that effect is available. A `linear` struct has no drop block.
A drop block may write through a borrow the struct holds: a struct holding `&mut Buf<T>` declares `drop with Free in home { self.b.truncate(self.lo) }` and destroys the borrowed buffer's elements when it is dropped, as `std::map`'s `drain` iterator empties the map's buffer, even when the loop over it ends early.

```weir
effect Log {
    fn line(m: Str);
}

handler Trace for Log {
    fn line(m) {
        event(m)
    }
}

struct Conn {
    name: Str,
} drop with Log {
    line(self.name)
}

handler Ignore for Throw<Str> {
    fn throw(m) {
        event(m)
    }
}

fn fail() with Throw<Str> {
    throw("failed")
}

fn main() {
    with Trace;
    let _a = Conn { name: "close a" };
    with Ignore {
        let _b = Conn { name: "close b" };
        fail();
        event("not reached");
    };
    event("end of block");
}

//> outcome: value ()
//> trace: close b, failed, end of block, close a
```

A drop block's capabilities are resolved by effect, not position: each takes the first capability of its effect that the destruction supplies (core.md R-DropRow clause 15), so two of one effect are always the same capability.

### 5.7 `impl`

```ebnf
impl   = "impl" [ tparams ] ty "{" ( [ "pub" ] ( method | const ) )* "}" ;
method = [ hint ] "fn" name [ tparams ] "(" [ recv [ "," ] ] param,* ")" [ "->" ty ] [ "within" bexpr ] [ row ] [ requires ] [ ensures ] [ where ] block ;
recv   = "self" | "&" "self" | "&" "mut" "self" ;
```

An `impl` block attaches methods to a type declared in the same module. A method with a receiver is called `x.m(…)`: `&self` borrows `x`, `&mut self` borrows it exclusively, and `self` takes it by value. A method without a receiver is called on the type, `T::m(…)`. Inside, `Self` is the type, and `Self::x` names what `T::x` does: `Self::new(…)` calls the type's function `new`, at the type arguments the call infers in a generic `impl` too, `Self::N` an associated const, and in an `impl` of an enum `Self::V` (`Self::V(…)`) a variant, in an expression or a pattern. Outside an `impl` or trait `Self` names nothing (`S-Name`). A type may have several `impl` blocks, each with its own type parameter bounds.

```weir
struct Meter<T: copy> {
    last: T,
    count: Int,
}

impl<T: copy> Meter<T> {
    fn new(first: T) -> Self {
        Self { last: first, count: 0 }
    }

    fn record(&mut self, v: T) {
        self.last = v;
        self.count +%= 1;
    }

    fn finish(self) -> (T, Int) {
        (self.last, self.count)
    }
}

fn main() -> Int {
    let m = Meter::new(0u8);
    m.record(7);
    m.record(9);
    let (last, count) = m.finish();
    Int::from(last) +% count
}

//> outcome: value 11
//> trace:
```

An associated const, `const N: T = e;` (§5.10), is named on the type, `T::N` or `Self::N`, and is private to the module unless written `pub`, as a method is. It shares the type's names with its methods, and is found before a trait's associated const of the same name. An `impl` with type parameters has none (`S-Type`): a `const` has one value.

```weir
struct Celsius: forget copy {
    deg: Int,
}

impl Celsius {
    pub const FREEZING: Celsius = Celsius { deg: 0 };
    const BOIL: Int = 100;

    fn boiling() -> Self {
        Self { deg: Self::BOIL }
    }
}

fn main() -> Int {
    Celsius::boiling().deg -% Celsius::FREEZING.deg
}

//> outcome: value 100
//> trace:
```

### 5.8 Traits, impls and coherence

```ebnf
trait = "trait" Name [ tparams ] "{" titem* "}" ;
titem = "fn" name [ tparams ] "(" [ recv [ "," ] ] param,* ")" [ "->" ty ] [ "within" bexpr ] [ row ] [ ensures ] ";"
      | [ hint ] "fn" name [ tparams ] "(" [ recv [ "," ] ] param,* ")" [ "->" ty ] [ "within" bexpr ] [ row ] block    (* a provided method *)
      | "type" Name ";" | "row" Name ";" | "const" NAME ":" ty [ "=" expr ] ";" ;    (* at most one `row` *)
trait_impl = "impl" [ tparams ] qname [ targs ] "for" ty "{" ( method | "type" Name "=" ty ";" | const )* "}"
           | "impl" Name [ tparams ] qname [ targs ] "for" ty "{" method* "}"   (* a named impl: a derive *)
           | "impl" [ tparams ] qname [ targs ] "for" ty "=" qname ";" ;        (* take a named impl *)
```

A trait declares methods that types implement; a trait method with a body is provided to every implementor and cannot be overridden. `impl Tr for T` implements it, and a bound `T: Tr` (§5.9) lets generic code call the methods. A trait may declare associated types (`type Item;`, written `Self::Item` or `I::Item`) and constants, and at most one associated row, `row E;`, which its methods name as `Self::E` (`fn next(&mut self) -> Option<Self::Item> with Self::E;`) and generic code as `T::E` (§5.4). An impl's row is the effects its methods' rows write plus the rows of its type parameters it names (`Map<I, F>`'s is `I::E` and `F::E`); it is not written. `Iterator` and the closure traits `Fn0`–`Fn3` declare one. **Coherence**: a program has at most one impl of a trait for a type, written in the module of the trait or of the type; a second one is ``S-Coherence: duplicate `impl` of `Named` for `Int` ``. The comparison operators use std's `Eq` and `Ord` (`std::cmp`): a type compares once it has an impl, and `impl Eq for T = DeriveEq;` takes the field-by-field one (likewise `DeriveOrd`, `DeriveHash`, and `DeriveClone` of `std::clone`). `impl Ordinal for Dir = DeriveOrdinal;` gives an enum `d.ordinal()`, its variant's index in declaration order (a `usize`, the payload ignored; a struct's is 0), where Rust writes `d as usize`; built with `-O` it is a load of the tag for an enum of at most 256 variants, and a few compares past that. No fact bounds it by the variant count, so `table[d.ordinal()]` needs `Panic` or a test. A named impl's body names what its own module names, wherever `impl … = H;` installs it: a `fn field` beside `impl Encode for P = DeriveEncode;` leaves the derive calling `Encoder`'s op `field`.
An associated `const` with a value is not a provided method: an impl may give its own, and generic code reading `T::C` reads the implementing type's, so a per-type constant is the way to vary what generic code does by type (a `const` of `fn` type cannot be called, `(T::F)(x)`).
A bound `T: Tr` hands generic code one capability for the whole trait, and its row is the union of the methods' rows: one method that may halt (`with Panic`) makes a call of any other method through the bound need `Panic` too. So a trait keeps the effect out of its methods and leaves it to the caller: std's `Sum` offers `checked_plus` and `wrapping_plus`, and `Iterator::sum` is what halts.

Finding the impl a use needs follows the bounds of the impls it matches, in turn: an impl `impl<Q: Run, P: Step<Out = Q>> Run for W<P>` needs `Run` again at the type `P`'s `Step` hands on, so impls whose bounds hand on ever larger types never finish, and resolution stops at a fixed budget (8192 type constructors matched for one use, never time) with an `R-Canon` error at the use, naming the first and last bounds it followed (core.md R-Canon clause 13). The budget also limits how large a type a structural impl resolves: `Debug` of `Option` nested 125 times around `Int` resolves, 126 times is that error. `weir build` nests the instances of impls as deep as that resolution went, so impls that step a small type through hundreds of nested instances (a binary counter) build; a function or a non-canonical handler's clause instantiated inside 128 of its own instances is refused as outside the native slice. The parser refuses an expression, block or type nested more than 1000 levels deep ("nesting too deep"), which bounds every type a program writes.

A required method may take type parameters of its own, as Rust's `FromIterator::from_iter<I: Iterator<Item = T>>(iter: I) -> Self` does. Such a method is no operation of the trait: each impl's is a function of the implementing type, called on it (`Stack::from_iter(it)`, `x.m(a)`), and each impl must write it with the trait's count of type parameters and parameters. Generic code cannot call it through a bound (`C::from_iter(it)` with `C: FromIterator<T>` is an error naming the call on a type). A trait's receiver-less method is called on any struct or enum, a generic one with its type arguments inferred: `let b: Buf<Int> = Buf::from(stack);`.

```weir
use std::cmp::{DeriveEq, Eq};

trait Shape {
    fn area(&self) -> Int;

    fn bigger(&self, than: Int) -> Bool {
        self.area() > than
    }
}

struct Square: copy {
    side: Int,
}

impl Shape for Square {
    fn area(&self) -> Int {
        self.side *% self.side
    }
}

impl Eq for Square = DeriveEq;

fn largest<T: Shape + copy>(a: T, b: T) -> T {
    if a.area() > b.area() { a } else { b }
}

fn main() -> Int {
    let s = largest(Square { side: 2 }, Square { side: 3 });
    let same = s == Square { side: 3 };
    if same && s.bigger(8) { s.area() } else { 0 }
}

//> outcome: value 9
//> trace:
```

### 5.9 Generics and bounds

```ebnf
tparams = "<" tparam,* ">" ;
tparam  = name                                   (* lowercase: a region parameter, §7 *)
        | Name [ ":" bound ( "+" bound )* ] ;    (* uppercase: a type parameter *)
bound   = "copy" | "forget" | "linear" | "owned" | "portable" | "fix"
        | "drops" "{" qname,* "}"
        | qname [ "<" ( ty | Name "=" ty ),* ">" ]    (* a trait; `Item = T` fixes an associated type *)
        | "Fn" "(" ty,* ")" [ "->" ty ] ;             (* a closure, §3.8 *)
targs   = "<" ty,* ">" ;
where   = "where" ( ( Name | "Self" ) [ "::" Name ] ":" bound ( "+" bound )* ),* ;    (* bounds an associated type, or a type parameter of the fn *)
```

Functions, structs, enums, impls, traits, effects and handlers take type parameters. Generic code is checked once, against its bounds, never again per use; a type argument is inferred or written `f::<T>(…)`. With no bound, a `T` is a type whose values move and must be destroyed, so a generic function that *drops* a `T` says what that may need (rule R-TypeBound otherwise):

| bound | admits | lets the code |
|---|---|---|
| `copy` | `copy` types | copy values of `T` |
| `forget` | types whose destruction needs no code or capability | drop a `T` anywhere |
| `linear` | every type, linear ones included | nothing extra: it must consume each `T` exactly once |
| `drops {Alloc}` | types whose destructor uses at most the row entries named | drop a `T` where those are in the row; on an `impl`, it reaches each method for the entries its row names, so one block holds `push` (`with Alloc`) and `len` (no row) |
| `owned` | types that hold no borrow | store a `T` in something that outlives the call, such as what a callback made from a buffer the function then drops (`f: fn(&[u8]) -> Option<T>`) |
| `portable` | types that may move to another thread | send a `T` to another thread |
| `Tr`, `Tr<Item = U>` | types with an impl of trait `Tr` | call `Tr`'s methods on a `T` |
| `Fn(A) -> R` | closures and functions of that signature | call it, `f(a)`, where the row names `F::E` |

A function's bounds may also follow its signature, as in Rust: `fn f<T: copy>(x: T) where T: Ord` bounds `T` by `copy + Ord`, and `where I::Item: Sum` bounds an associated type, which only a `where` can write.

A `drops` bound on an `impl` is written once for the block: each method keeps the atoms its own row names, and a method whose row names none of them has no `drops` bound, as it would in a separate `impl<T>` block (surface.md §10). So `impl<T: drops {Alloc}> Stack<T>` holds `new` and `push`, which have `Alloc`, beside `len` and `pop`, which do not. A method that destroys a `T` needs the capability in its row: `fn drop_top(&mut self) { let _ = self.xs.pop(); }` in that block is ``error[R-TypeBound]`` at each call whose `T` owns memory, and the message names `with Alloc` as the edit. Two blocks, the bound on one, are the same program. A trait impl's method may destroy `T`s the same way, `with Alloc` from its trait's row (`impl<T: drops {Alloc}> From<Stack<T>> for Buf<T>`). An atom naming no effect and no capability of a method's row (`drops {Aloc}`) is ``error[S-Name]`` at the atom.

What a `T` destruction needs is counted by what the value owns: handing a callee an `&T`, or a view that only borrows `T`s (`xs.iter()`), destroys no `T`, so a method collecting `&T`s needs no bound on `T`.

```weir
use std::buf::{Buf};

fn keep_first<T: drops {Alloc}>(a: T, _: T) -> T with Alloc {
    a
}

fn fill<T: copy + owned>(v: &mut Buf<T>, x: T, n: Int) with Alloc {
    for _ in 0..n {
        v.push(x);
    }
}

fn main() -> Int with Alloc {
    let kept = keep_first(Box::new(1), Box::new(2));
    let v: Buf<Int> = Buf::new();
    fill(&mut v, 5, 3);
    *kept +% v.len().wrap::<Int>()
}

//> outcome: value 4
//> trace:
```

### 5.10 `const`, tests and attributes

```ebnf
const = "const" ( NAME | "_" ) ":" ty "=" expr ";" ;
const_fn = "pub" "const" "fn" … ;   (* a function another package's `const` may call *)
```

A `const` is a value computed at compile time and usable wherever a value is, and, when it is a `usize`, as an array length and, when a pattern can compare it, as a pattern (§4.2). Its type is frozen: a number, `Bool`, `char`, `Unit`, `Str`, a byte view `&[u8]`, an array `[T; N]` of a frozen `T` (`[Str; 4]`, `[(i64, Op); 22]`, `[[i32; 3]; 2]`), or a `forget` struct, enum or tuple of those; a `const` written as a variant that holds nothing may have any type (`const NONE: Option<Buf<u8>> = None;`), each use of it that variant. Each use by value is a copy of it; `&TABLE`, `&TABLE[i]`, `TABLE.iter()` and every other shared borrow is of the one the program keeps in read-only memory, copies nothing and lasts as long as the program (§2.4). One `const` has one address in a run; whether two `const`s, or a `const` and a literal, of equal contents share theirs is unspecified, as in Rust. An owner (`Box`, `[Box<T>; N]`), a value with a home, a `fn` value or another borrow is no `const`: write a function returning it, or a local. Its initialiser may call functions; arithmetic in it may trap, which is then a compile-time error. A compile-time `usize` must fit 32 bits, so that it means the same on every target (`R-Comptime`): `usize::MAX` is no `const` value.

Within a package, a `const` may call any of the package's functions whose row the compile-time root supplies (`Alloc`, `Free`, `Panic`). A function of another package, std's included, it may call only when that package declares it `pub const fn`, as Rust's `const fn` [from Rust]: the mark is in the function's interface (its `.iface` header reads `pub const fn`), so the package promises that its constants keep evaluating, and removing it is a breaking change (`weir interface --since`). Calling an unmarked one is `error[R-Comptime]` at the call, also when it is reached through a function of the `const`'s own package. A `const fn`'s body may in turn call only `const fn`s of other packages and no `extern`; it may still panic. A trait's methods and an `impl Tr for T`'s take no mark: a `const` reaches another package's trait impls only through the trait (core.md R-Comptime clause 8). std marks a function when what it runs stays in its own module: the integer methods, a byte's ASCII classes and case mappings, and the methods of `Option`, whose closure arguments run as the calling `const`'s own code, so `u8::try_from(k).unwrap_or(0)` fills a table; a method that runs a trait's impls from other modules (`Option::cloned` through `Clone`) stays unmarked. `Result`'s methods are not marked yet. Each `const` runs on at most ten million units of fuel (the units `--max-fuel` counts, not the machine steps `--trace-steps` prints), ten times what `weir test` gives a test, about a second of the interpreter: past them the `const` is `error[R-Comptime]`, "evaluating `T` exhausts its 10 million units of fuel per `const`", and the message says to split the computation over several `const`s or compute the value at start-up.

A `const` may stand among a block's statements [from Rust]: its name is in scope in the whole of that block and nowhere else, and hides an outer one. It is computed at compile time all the same, so its initialiser names `const`s, functions and types, never a local (`S-Name`) or a type parameter (`W-Name`) of the function around it.

A `const` named `_` is a compile-time check [from Rust: `const _: () = assert!(…);`]: `const _: Unit = examples();` evaluates `examples()` as every `const` is evaluated, under `weir check` (`--lib` too), `weir run`, `weir test` (in a package, of every module) and `weir build`, so an initialiser that panics stops the program with `error[R-Comptime]` (idioms.md §26). Nothing can name it: a module declares any number of them, `_` in an expression is `S-Name` (`` `_` is not in scope ``), and `pub const _` and a `const _` in an `impl` or a trait are `S-Name`. It is a root of `S-UnusedItem`'s reach (§11), so what it calls is used. A named `const` nothing reads is evaluated all the same, and `S-UnusedItem` reports it with a help line to name it `_` when it is such a check.

An attribute, `#[…]` on its own line, goes before an item, each kind at most once; std's own `#[builtin]` declares what the compiler implements (§10), and the others are these. `#[test]` before a private `fn` with no parameters and no result marks a test: `weir test file.weir` runs each one as a program of its own, and a test passes when it returns. Like `main`, a test's row may name only what the root supplies (§9.4). `std::test` has `assert`, `assert_eq`, `assert_ne`, `expect_panic` and the forms §12 lists; a failing `assert_eq(a, b)` halts `"assert_eq failed: left <a>, right <b>"`, each value as `std::debug::Debug` shows it (Rust's `{:?}`), and its row is `Panic, Free`. `#[on_abort = f]` before a `linear` struct names the function that consumes a value when an abort unwinds past it (§3.12). The lines closing this program are what `weir test` prints.

```weir
use std::test::{assert, assert_eq};

const LIMIT: usize = 4;
const MAGIC: [u8; 4] = [0x7f, b'E', b'L', b'F'];
const AREA: Int = square(12);

fn square(x: Int) -> Int with Panic {
    x * x
}

#[test]
fn constants() with Panic, Free {
    let buf = [0u8; LIMIT];
    assert_eq(AREA, 144);
    assert_eq(buf.len(), 4);
    assert_eq(Int::from(MAGIC[1]), 69);
}

#[test]
fn fails() with Panic {
    assert(square(1) == 2, "square(1) is not 2");
}

//> test constants: ok
//> test fails: FAILED
//>   outcome: halt "square(1) is not 2" at 21:5
//>   trace: fatal:square(1) is not 2
//> 2 tests: 1 passed, 1 failed
```

An *inline hint* before a function, a method or a handler's clause asks `weir build` to inline its calls [from Rust]: `#[inline]` where the optimiser finds it worth it, a little more readily than unhinted, `#[inline(always)]` at every call and `#[inline(never)]` at none. `#[cold]` marks what is seldom called, a failed check's report: its calls are not inlined, and the code around them is laid out for the branch that avoids them. It is a hint, never a requirement, and nothing but native code reads it: the program checks, runs, explores and tests alike with it or without it, and it is no part of an interface (`weir doc` does not show it). A generic function's hint holds for every instance, and a trait's provided method's for every type's call of it. A hint anywhere else is `error[S-Inline]`, whose message says why: on a struct, an enum, a `const`, an effect, a handler, a trait, an `impl` block or a `use`, which are no calls; on an `extern` function, whose body stands for C code a build may link in its place; on a trait method with no body; twice; or with another argument than `always` or `never`. Measure before keeping one: a hint that makes one caller faster can make another slower.

```weir
effect Ask {
    fn get() -> Int;
}

handler Seven for Ask {
    #[inline(always)]
    fn get() {
        7
    }
}

#[inline]
fn square(x: Int) -> Int with Panic {
    x * x
}

#[inline(never)]
fn cold(x: Int) -> Int {
    x +% 1
}

fn main() -> Int with Panic {
    square(with Seven { get() }) + cold(1)
}

//> outcome: value 51
//> trace:
```

### 5.11 Reflection: `comptime for`

`comptime for v in variants::<T>() { … }` repeats its body once per variant of `T`, `comptime for f in fields::<T>() { … }` once per field of a struct `T`, and `comptime for f in v.fields() { … }` once per payload field of the variant `v`; `T` is a concrete struct or enum, or a type parameter bounded `reflect(Tr, …)`, which also lets a field's value use each `Tr` (tutorial.md "Derived impls"). The body is checked once, over an abstract variant or field, and runs once per variant or field of the type (core.md W-FieldLoop). In it `v.name` and `f.name` are the binder's name as the program wrote it (a `Str`; a struct is one variant named after it, a variant's fields without names are `0`, `1`, …), `v.index` and `f.index` its place in declaration order (a `usize`), and `type_name::<T>()` names a type. A name is never empty, whichever variant or field the body is checked for, so `v.name.as_bytes()[0]` needs no test and no `Panic` (§3.7), written in place or after `let name = v.name.as_bytes();`; a later byte needs a test, since no one name's length is known there.

`[v](p)` matches the variant `v` and binds `p` to a borrow of it, whose field `f` is `p.[f]`. A reflected literal builds a value: `[v] { [f]: e }` is the variant `v`, `e` evaluated once per payload field `f` as that field's value (`T { [f]: e }` builds a struct), and `[v] {}` is the variant `v` itself, evaluating nothing. `[v] {}` is written where the declaration of the type `v` ranges over gives no variant a payload field: the body is checked once for every variant, so an enum with a field in any variant is refused (`W-FieldLoop`, naming that variant), and so is a type parameter, whose `reflect` bound promises nothing of payloads; there `[v] { [f]: e }` builds it.

```weir
enum Colour: copy { Red, Orange, Yellow, Green, Blue, Violet }

fn by_initial(c: u8) -> Option<Colour> {
    comptime for v in variants::<Colour>() {
        if v.name.as_bytes()[0] | 0x20 == c { return Some([v] {}) }
    };
    None
}

fn colour_index(c: u8) -> Option<usize> {
    comptime for v in variants::<Colour>() {
        let name = v.name.as_bytes();
        if name[0] | 0x20 == c { return Some(v.index) }
    };
    None
}

fn main() -> usize {
    let found = match by_initial(b'g') { Some(Colour::Green) => 10, _ => 0 };
    let at = match colour_index(b'b') { Some(i) => i, None => 0 };
    found +% at
}

//> outcome: value 14
//> trace:
```

## 6. Effects and handlers

An *effect* is a named set of operations. Code that performs one needs the effect in its row; a *handler* installed around that code decides what each operation does. Allocation, errors, panics, I/O, time, tasks and threads are all effects, so a signature says everything its function may do, and the caller chooses how.

### 6.1 Effect declarations

```ebnf
effect = "effect" Name [ tparams ] [ ":" qname ( "+" qname )* ] [ "default" cattr+ ] "{" op* "}" ;
op     = [ kind ] "fn" name "(" param,* ")" [ "->" ty ] [ ensures ] ";" ;
kind   = "tail" | "fallible" | "raise" | "terminal" | "linear" | "once" ;
```

Each operation has a signature and a control kind (§6.2), `tail` when none is written. `effect A : B` makes `A` include `B`'s operations: a handler for `A` implements them all, and a capability of `A` serves code that asks for `B`. An effect may take type parameters (`Throw<E>`). `default` gives the attributes (§6.6) a bare mention of the effect in a row stands for.

A parameter of `fn` type may be `held` (`fn spawn(f: held fn())`): a clause may keep the closure past the operation, as a task its executor runs (core.md R-Held). `held(g)` also names the operation's parameter `g: &Group`, a task group the executor counts the task in (`std::task::Tasks.spawn_in`); `Group` is a type only executors' operations and the state of a handler like `std::task::Scope` name, and code forks through `Scope` instead (§12).

A parameter of `fn` type may carry a limit (§6.7): `fn go(f: fn() -> Int within edges {})` holds the closure handed to it at the perform, its edges included, as a function parameter's limit holds its caller's, by the op's declaration whatever its clause writes; a closure that suspends there is `R-Envelope` at the perform.

```weir
effect Reader {
    fn read() -> Int;
}

effect Store : Reader {
    fn write(v: Int);
}

handler Cell(mut v: Int) for Store {
    fn read() {
        self.v
    }
    fn write(v) {
        self.v = v;
    }
}

fn peek() -> Int with Reader {
    read()
}

fn bump() -> Int with Store {
    write(peek() +% 41);
    peek()
}

fn main() -> Int {
    with Cell(1) { bump() }
}

//> outcome: value 42
//> trace:
```

A bare call is looked up as a local, then an item, then an operation. A function the file imports and an operation in scope of one name and as many arguments are `S-Name` at the call, naming both: write `Store.write(v)` for the operation, or import the function under another name (`use m::{write as put};`).

### 6.2 Control kinds

An operation's control kind says what its handler may do with the code that performed it, and so what that code must be ready for:

| kind | the handler's clause | for the code that performs it |
|---|---|---|
| `tail` | returns the operation's result | an ordinary call |
| `fallible` | returns the result, or `abort(v)`: the whole `with` block ends with value `v` | may not come back: an *abort point* |
| `raise` | never returns; its value becomes the value of the `with` block | never comes back (the result type is `!`): an abort point |
| `terminal` | never returns; ends the process, running no cleanup | never comes back; nothing to clean up |
| `linear` | takes the rest of the computation as a continuation `k` and must resume it exactly once, now or later | may be suspended, and always continues |
| `once` | takes `k` and resumes it once or cancels it | may be suspended, and may be cancelled: an abort point |

At an abort point, the values the performing code holds are destroyed as it unwinds, and a `linear` value is consumed by its type's canonical abort consumer, or else must be guarded with `on_abort` (§3.12). A handler may implement an operation at a *stricter* kind than declared, which promises more to the code inside: `fallible` as `tail` (never aborts), `raise` as `terminal`, `once` as `linear` or `tail`, `linear` as `tail`. The kind is written before the clause's `fn`; unwritten, it is the operation's. A function is checked against the kind of the handler it is given: one that holds a linear value across a `fallible` operation is accepted with a handler that implements it `tail`, and with another the call is rejected (rule R-Bound). A `tail` clause of another effect is judged by the kind the operation declares, not by its handler's: a `once` operation implemented `tail` still cannot be performed inside a `tail` clause such as `Fmt::put`'s (R-Conform).

```weir
effect Ctl {
    fallible fn get(key: Str) -> Int;
    raise fn fail(m: Str) -> !;
    linear fn pause();
    once fn wait() -> Int;
}

handler H(mut waits: Int) for Ctl -> Int {
    fn get(key) {
        if key == "port" { 8080 } else { abort(-1) }
    }
    fn fail(m) {
        event(m);
        -2
    }
    fn pause() cont k {
        event("paused");
        resume k(())
    }
    fn wait() cont k {
        if self.waits == 0 {
            self.waits = 1;
            resume k(7)
        } else {
            cancel k;
            -3
        }
    }
}

fn run(key: Str, twice: Bool, bad: Bool) -> Int with Ctl {
    let p = get(key);
    pause();
    let w = wait();
    if twice {
        wait();
    }
    if bad { fail("failed") }
    p +% w
}

fn main() -> Int {
    let a = with H(0) { run("port", false, false) };
    let b = with H(0) { run("host", false, false) };
    let c = with H(0) { run("port", true, false) };
    let d = with H(0) { run("port", false, true) };
    a +% b +% c +% d
}

//> outcome: value 8081
//> trace: paused, paused, paused, failed
```

The four runs give 8087 (every clause returned or resumed), -1 (`get` aborted), -3 (the second `wait` was cancelled) and -2 (`fail` raised).

### 6.3 Handlers and their state

```ebnf
handler = "handler" Name [ tparams ] [ "(" ( [ "mut" ] name ":" ty ),* ")" ] [ ":" hattr+ ]
          "for" qname [ targs ] [ "in" name ] [ "->" ty ] [ "within" bexpr ] [ row ] "{" clause* [ finally ] [ forward ] "}" ;
hattr   = "shared" | "strict" | "cross" | "fix" | "destruct" | "link" | "model" ;
clause  = [ hint ] [ kind ] "fn" name "(" ( name [ ":" ty ] ),* ")" [ "cont" name ] block
        | [ hint ] "fn" "_" tparams "(" name ":" "Op" "," name ":" ty ")" "->" ty block ;    (* §6.8 *)
finally = "finally" [ "[" name "]" ] block ;
forward = ".." qname ;    (* §6.5 *)
```

A handler implements every operation of one effect, a clause each, or names with a last item `..c` where the operations it writes no clause for go (§6.5). Its parenthesised fields are its *state*: set by the arguments of the `with` that installs it, read as `self.f`, written only when declared `mut`, and alive as long as the `with` block. A clause's parameter types are the operation's and may be left out. The handler's own row lists the effects its clauses perform; they are taken where the handler is installed. `-> T` declares the type of the value the handler's `with` blocks have, which is what a `raise` clause or an `abort(v)` produces. `for Alloc in c` declares an allocator that serves the region of another (§7). `link` and `model` make a handler a foreign effect's (§5): the one calling its C library and the one the interpreter installs in its place, at most one of each per effect, a model only beside a `link` handler. Since the root installs them, neither has fields or type parameters, their rows name only root effects (`with Alloc in heap`), their effect's operations are `tail` or `terminal`, and the model writes the `link` handler's other attributes (rule W-Root); a model keeps what it simulates behind the values its operations return.

```weir
effect Counter {
    fn tick() -> Int;
}

handler Count(mut n: Int, step: Int) for Counter with Panic {
    fn tick() {
        self.n += self.step;
        self.n
    }
}

handler Catch for Throw<Str> -> Result<Int, Str> {
    fn throw(e) {
        Err(e)
    }
}

fn count() -> Int with Counter, Throw<Str> {
    tick();
    if tick() > 15 { throw("too far") }
    tick()
}

fn main() -> Int with Panic {
    let small = with Catch { with Count(0, 5) { Ok(count()) } };
    let large = with Catch { with Count(0, 10) { Ok(count()) } };
    if let Err(m) = large { event(m) }
    small.unwrap_or(-1)
}

//> outcome: value 15
//> trace: too far
```

A clause's borrow of the state lives as the state does. `&*self.h` or `&**self.b` over a field `h: &mut T` or `b: &mut Box<T>` reborrows through the handler's state, as a reborrow through `&'a mut &'b mut T` lives for `'a` in Rust, and so does an `&mut` read out of one (`let r = self.h`) (R-Loan clauses 3 and 23, design decision 84). No borrow of state that a clause or `finally` may write leaves its clause as an operation's result or a `resume` value (rule R-HandOut clause 8). Such a value may borrow the state only through an *unwritten* field, one that

- is not declared `mut`;
- is plain through shared borrows: no `Mutex` payload, handle's target, raw storage, code or type parameter, and no `Atomic` of a `Ptr` (an `Atomic` of an integer or `Bool` is plain);
- has a type that reaches no `&mut` at any depth.

The third is the one that is easy to miss: a field `k: &mut Int` not declared `mut` is still written, since a clause or a callee it is handed writes through it, so `handler Over(k: &mut Int) for Peek { fn peek() { &*self.k } }` with `fn peek() -> &Int` is ``error[R-HandOut]: the value of clause `peek`, the op result, outlives this code, and it borrows the handler's state, which ends first`` at `&*self.k`. Such state is lent inward, to a callback the operation takes (`fn peek(f: fn(&Int) -> Int) -> Int` answered by `f(self.k)`), or returned as a copy (docs/idioms.md §11). A borrow through an unwritten field of the handler's own (`&self.limit` with `limit: Int`) still borrows the state: it is not the `with`'s value (rule R-Escape), and another operation of the same handler, unless the handler is `shared`, is ``error[R-Loan]`` while it is live. Past a shared `&` (`r: &T`) a reborrow keeps what it points to: a handler that only reads holds `&T`, and its results, borrows of the caller's storage, outlive the `with`.

A `shared` handler's `mut` fields are cells, as Rust's `Cell<T>` (rule R-SharedState, design decision 87): every clause of the instance may write them in place, so no clause borrows one. A clause reads such a field by copy (`self.n`, `self.v[i]`) and writes it by assignment or a built-in that lends nothing (`self.n = e`, `self.v[i] = e`, `replace(&mut self.n, e)`); `&self.n`, `&mut self.n`, `&self.v[0]` or `match &self.e` there, of the field, its fields or what its `Box`es hold, is ``error[R-SharedState]: this borrows `self.n`, a `mut` field of a `shared` receiver's state, …``. An unwritten field (above) is frozen and lent (`fn peek() { &self.limit }`), and `finally`, which is no operation, borrows either kind. A struct-typed field is changed by copying it out, changing the copy and storing it back (docs/idioms.md §13); a handler that must lend state it changes lends it inward (docs/idioms.md §11).

### 6.4 Installing a handler: `with`

```ebnf
with = with_head block ;
with_head = "with" [ name "=" ] Name [ "::" targs ] [ "[" cap,* "]" ] [ "(" expr,* ")" ]
          | "with" name ;    (* a region owner, §7 *)
```

`with H(args) { body }` builds an instance of `H`, runs `body` with it as the innermost handler of its effect, runs the handler's `finally`, and has the body's value (or the value of the clause that ended it). Operations bind to the innermost handler of their effect in the code *as written*: a function's row entries are the capabilities its caller passed, whatever is installed elsewhere. `with c = H { … }` names the capability, so that code can pick between two handlers of one effect (`c.op(…)`, `f[c](…)`); §5.4 has an example.

As a statement, `with H;` installs the handler from here through the end of this block, including its tail expression. Thus `{ setup(); with a = A; with B; f() }` means `{ setup(); with a = A { with B { f() } } }`: `B` can use `a`, and its `finally` runs before `A`'s. With nothing left in the block the body is `()`. This works for a region activation too (`with scratch;`). Inside an expression, including a `let` initialiser, write the braces.

### 6.5 Clause forms: `cont`, `resume`, `cancel`, `abort`, `finally`

A clause's value answers its operation: `fn size_errno(f) { Ok(0) }`. So does an early `return v`, and the error a `?` gives back. Of a `once` or `linear` operation the caller waits while the clause runs, so the clause may itself perform operations that wait; when a `once` clause aborts, its caller is unwound first, and a `linear` clause may not abort (`error[R-Bound]` where the `with` gives it a capability that does).

**Passing the rest on**: `..c`, a handler's last item, hands every operation it writes no clause for to the capability `c` of its row, named by its own name or its effect's.

```weir
effect Store {
    once fn read(k: Int) -> Result<Int, Int>;
    once fn write(k: Int, v: Int) -> Result<Unit, Int>;
    linear fn close(k: Int);
}

handler Shelf: shared for Store {
    fn read(k) {
        Ok(k *% 10)
    }
    fn write(_k, _v) {
        event("written");
        Ok(())
    }
    fn close(_k) {
        event("closed")
    }
}

// A `Store` that refuses writes: the rest go to the `Store` it is installed in.
handler ReadOnly: shared for Store with Store {
    fn write(_k, _v) {
        Err(30)
    }
    ..Store
}

fn main() -> Int {
    with Shelf;
    with ReadOnly;
    let refused = write(1, 2).is_err();
    close(1);
    if refused { read(4).unwrap_or(0) } else { -1 }
}

//> outcome: value 40
//> trace: closed
```

An operation added to the effect later is passed on too, so a handler that must decide about each one (a sandbox) writes every clause. An operation with a callback or `held` parameter, or a result borrowed from its handler's state, cannot be passed on (`error[S-Forward]`), and `for Alloc in up with up: Alloc { ..up }` serves an outer allocator's region.

**`cont k`** is for a clause that resumes later, elsewhere or never: it names the continuation of the code that performed a `linear` or `once` operation. `resume k(v)` runs that code on, with `v` as the operation's result, and returns when the `with` body ends or suspends again; `k` is consumed, so it is resumed at most once. `cancel k` (a `once` continuation only) unwinds the suspended code instead, running its destructors and `on_abort` guards. A clause may also store `k` in the handler's state (a `Queue<T, once>`, or a `Slots` table) and resume it later, which is how schedulers and executors are written. `abort(v)` in a `fallible` clause ends the `with` block with `v`. `finally { … }` runs once when the `with` body is over, however it ended, and is where a handler resumes what it parked. The handler's fields end there: each one that owns something and that `finally` has not moved out is destroyed at its end, in declaration order, or where the `with` ends when the handler writes no `finally`, so a handler may own a `Buf` or a `HashMap` with nothing more to write than `with Free` in its row (`error[R-DropRow]` at the field without it). A `linear` field must be consumed in `finally`.

```weir
use std::sched::{drop_empty, pop, push, queue};

effect Task {
    once fn park();
}

handler Scheduler(mut q: Queue<Unit, once>) for Task {
    fn park() cont k {
        event("parked");
        push(self.q, k)
    }
    finally {
        event("waking");
        let k = pop(self.q);
        resume k(());
        drop_empty(self.q)
    }
}

fn main() {
    with Scheduler(queue()) {
        event("start");
        park();
        event("resumed")
    }
}

//> outcome: value ()
//> trace: start, parked, waking, resumed
```

### 6.6 Policy attributes

```ebnf
cattr = "portable" | "any" | "migrates" | "local" | "cross" | "shared" | "quiet"
      | "{" ( name ":" kind ),* "}" ;    (* accept only handlers giving these operations these kinds *)
```

These words say how a handler treats tasks and threads, and what a function may assume of a capability it is given. On a handler they follow the `:` after its state (`hattr`, §6.3); on a row entry they follow the effect (`with Tasks portable cross`); an effect's `default` gives the ones a bare entry stands for. No `.iface` prints a `default`: changing one moves only the bounds of the `pub fn`s whose rows name the effect bare, so a default added to an effect no `pub fn` names leaves every `.iface` as it was.

| word | written on | meaning |
|---|---|---|
| `shared` | a handler | its capability may be used by several tasks or threads at once, so its clauses see the state shared: they change it only through atomics and mutexes |
| `strict` | a handler | a task suspended in one of its operations may be resumed on another thread, so everything the task holds across the suspension must be portable (an `Rc` is not: rule R-Migrate) |
| `cross` | a handler, a row entry | a closure given to an operation (a spawned task) may start on another thread, so it may not capture what is not thread-safe (rule R-Spawn) |
| `portable` | a row entry, a type bound | the capability (or type) may itself be sent to another thread: one served by a `shared` handler, or by a handler with no state (no fields, and no foreign library behind it), whose operations see nothing a thread could race on; the function may still not assume `shared` (rule R-ShareCap) |
| `migrates` | a row entry | performing an operation may move the caller to another thread: the entry accepts `strict` handlers |

A private function writes none of this: the checker infers what its body needs. A `pub fn` states it, because other modules are checked against its signature alone.

```weir
use std::task::{Pool};

effect Jobs default portable migrates cross {
    fn run(f: fn());
}

handler Inline: shared cross for Jobs {
    fn run(f) {
        f()
    }
}

pub fn work(done: &Atomic<Int>) with Jobs {
    run(|| {
        let _ = done.fetch_add(1, SeqCst);
    })
}

fn main() -> Int with Alloc, Reactor, Sys, Threads {
    let done = atomic(0);
    with Inline { work(&done) };
    with Pool(slots(), 2, atomic(false)) {
        spawn(|| {
            let _ = done.fetch_add(10, SeqCst);
        })
    };
    done.load(SeqCst)
}

//> outcome: value 11
//> trace:
```

### 6.7 Limits, `realtime` and `within`

```ebnf
limit  = "limit" name "=" bexpr ";" ;
bexpr  = bterm ( "+" bterm )* ;
bterm  = qname                                                  (* a limit by name *)
       | [ "names" ( "any" | ( "only" | "except" ) "{" qname,* "}" ) ]
         [ "ground" [ "except" ] "{" gatom,* "}" ] [ "edges" "{" ( "A" | "S" ),* "}" ] ;    (* at least one, in this order *)
gatom  = (* `heap` `block` `io` `halt` `thread` `diverge` `foreign` *) ;
within = "within" bexpr block ;
```

A limit says what code may do while it runs, through anything it calls, the callbacks it is handed and the handlers it is given included. It has three components. `names` is which operations it may perform on capabilities it is given: `any`, `only { … }` or `except { … }` a list of effects, each standing for the operations it declares and those of the effects it includes; an effect that declares none, such as `Sys` or `Loopback`, stands for what the built-ins taking its capability do, so `names only { Signal }` excludes `sys_run`. `ground` is what may happen underneath: allocating from the heap (`heap`), blocking (`block`), I/O (`io`), halting the process (`halt`), starting threads (`thread`), looping with no bound (`diverge`), running foreign code (`foreign`); `ground except { … }` is every atom but those. `edges` is whether it may abort (`A`) and suspend (`S`). An omitted component is unconstrained, and `+` keeps what both sides allow.

Written on a function, a limit is a ceiling, not a grant: `within steady` means the function does nothing outside it, and every handler it is given must keep its own clauses inside it too. The function still lists each capability it uses in its row, after the limit; `within` takes any bound expression, so `within steady + names only { Signal }` meets two. The prelude's `realtime` is `ground { halt } edges { A }`: code within it cannot allocate from the heap, block, do I/O or suspend. Something the body does outside its limit is the error `R-Residual`; a handler supplied from outside it is `R-BoundSupply`. The root supplies `main`'s and each test's capabilities, so a limited `main` is held the same way: `fn main() within realtime with Alloc` is `R-BoundSupply`, since the root's `Alloc` takes the heap; such a `main` installs what it needs (`FixedBuffer`, `RtFailsafe`) from capabilities whose root handlers stay inside the limit, such as `Process`.

One capability can be bounded alone, after its effect in the row: `with Alloc row {Process, halt}` accepts only an allocator whose clauses perform at most `Process` and charge at most `halt`. A wildcard in the same words as a limit stands for every effect, or every effect but some, beside a set of ground atoms: `row {names any ground {halt}}` admits any operation but nothing underneath except halting, and `row {names except {Stdout}}` any but `Stdout`'s; an omitted `ground` admits every atom. This is the form in which the checker states, and offers to declare, what a `pub fn` needs of a capability.

```weir
limit steady = realtime + names only { Signal, Panic, Process };

fn gain(sample: Int) -> Int within steady with Panic {
    sample * 2
}

fn main() -> Int with Signal, Process {
    with RtFailsafe { gain(21) }
}

//> outcome: value 42
//> trace:
```

`RtFailsafe` is the prelude's panic handler for such code: it records `"fault"` through `Signal` and stops the process, which only halts, so its clauses stay inside the limit. The root's own `Panic` handler formats and allocates, and passing it to `gain` is `R-BoundSupply`.

Limited code unwraps a `Result` without showing its error: `Result::unwrap` and `expect` run the error's `Debug` impl to put it in the halt (§2.6), which may diverge, so `r.unwrap()` in `gain` is ``R-Residual: the residual row of `gain` contains `diverge`, which `steady` excludes``. `r.ok().unwrap()`, `r.ok().expect("m")` and a `match` run nothing of the error's and stay inside `realtime`; the same holds in a `terminal` clause, which performs no `diverge` (`R-Conform`).

The prelude's other limit, `nopause`, is `edges { A }`: code within it may allocate, block and abort, but never pauses, so no other task runs before it returns. What counts is what the code may do, not what its row could: a function that only reads a clock, `Instant::now()`, is within `nopause` and `realtime`, though `Clock` also has `sleep`. A function `nap` that sleeps is refused with a plain `Clock` in its row: ``R-Residual: `sleep` may pause, but `nap` promises not to``. Written `Clock {sleep: tail}`, the row accepts only a clock whose `sleep` answers without pausing, and the caller supplies one:

```weir
use std::sim::{SimClock};
use std::time::{Clock, Duration, Instant, sleep};

fn stamp() -> Instant within nopause with Clock {
    Instant::now()
}

fn nap() within nopause with Clock {sleep: tail} {
    sleep(Duration::from_millis(1))
}

fn main() -> Int {
    with SimClock(0);
    let from = stamp();
    nap();
    from.elapsed().as_nanos()
}

//> outcome: value 1000000
//> trace:
```

A function type limits the closures it takes the same way, after its result type: `f: fn(i16) -> i16 within realtime`, or `within edges { A }` for a callback that may abort but not suspend. What the function hands such a closure for its own `with` row (`f: fn() within realtime with Alloc`, called `f()`) is held to the envelope as a handler handed to a limited function is. `within B { … }` limits a block: it is checked as the body of a function within `B`, and its value is the block's.

### 6.8 Effect-generic handlers

```ebnf
handler = "handler" Name "<" Name ":" "effect" ">" [ ":" hattr+ ] "for" Name [ row ] "{" clause "}" ;
clause  = [ hint ] "fn" "_" "<" tparam,* ">" "(" name ":" "Op" "," name ":" A ")" "->" R block ;
with    = "with" [ name "=" ] Name "::" "<" qname [ targs ] ">" block ;
```

A handler may take an effect as its parameter, `handler H<E: effect>`, and handle every operation of `E` with one clause, `_`. The handler is `for E` and names `E` in its row: inside the clause, `forward(args)` (or `E.forward(args)`) performs the intercepted operation on the next handler of `E` out and gives its result. The clause's `op: Op` says which operation it is (`Op` is `std::effect::Op`, which the handler's module brings in with `use std::effect::{Op};`; a program's own item may be called `Op`) (`op.effect`, `op.name`, and `op.index`, its position among the effect's operations, those it includes first); `args: A` is its arguments, `()` for none, the value for one, a tuple for two to six; `R` is its result. `A` and `R` are the clause's own type parameters, and their bounds are what the clause may do with arguments and results. The clause is checked once, for every effect it will ever handle. `with H::<X> { … }` installs it for effect `X`, and `with h = H::<X> { … }` names the capability; the compiler writes, once per `H::<X>` in the program, a handler of `X` whose clause for each operation calls `_` at that operation's kind.

An effect-generic handler has no state, `finally` or `-> T`: a clause that needs state performs an operation of another effect in its row, whose handler holds it. Each operation of `X` must be `tail`, `linear` or `once` (a `raise` or `terminal` operation never answers, and a `fallible` one's abort cannot cross `forward`), declare no `ensures` (the forwarded answer establishes none), take at most six owned values (no borrow, `keep` or `held`), and have argument and result types that meet the clause's bounds; otherwise the `with` is `S-EffectGeneric`, naming the operation. `forward` is `std::effect`'s effect `Forward<A, R>` (§12), and a bare `E` in the row takes its default, `portable migrates cross`, so the handler of `X` that `forward` reaches must be `portable`: `shared` (`Stripe` below) or stateless (§6.6).

```weir
use std::effect::{Op};

effect Shop {
    once fn charge(cents: Int) -> Int;
    fn ship(order: Int, receipt: Int);
}

effect Log {
    fn note(name: Str);
}

handler Logged<E: effect>: shared for E with E, Log {
    fn _<A, R>(op: Op, args: A) -> R {
        note(op.name);
        forward(args)
    }
}

handler Stripe(next: Atomic<Int>): shared for Shop {
    once fn charge(cents) cont k {
        resume k(self.next.fetch_add(cents, SeqCst))
    }
    fn ship(_order, _receipt) {
        event("shipped")
    }
}

handler Print for Log {
    fn note(name) {
        event(name)
    }
}

fn checkout(order: Int) -> Int with Shop {
    let receipt = charge(1999);
    ship(order, receipt);
    receipt
}

fn main() -> Int {
    with Print;
    with Stripe(atomic(100));
    with Logged::<Shop>;
    checkout(17)
}

//> outcome: value 100
//> trace: charge, ship, shipped
```

## 7. Regions and allocation

Every allocation belongs to a *region*, and every `Box`, `Rc`, `Arc` and `Buf` names the region it is in (`ty "in" region`, §2). Allocation is the effect `Alloc`, and an `Alloc` capability serves one region; `new` allocates through the `Alloc` serving the region its result type names.

- With no `in`, a type's region is the *caller's*: `fn make() -> Box<T> with Alloc` allocates wherever its caller's `Alloc` does. In `main` that is the root's heap, which `heap` names. As of 0.1.0 a `main` that writes `in heap` on a type must say so in its row too, `with Alloc in heap`: with a plain `with Alloc`, a `Box<Int> in heap` there is ``S-Cap: no `Alloc` capability serving region `heap` in scope``.
- `arena()` creates a region owned by a local. `with a { … }` makes it the place `new` allocates inside the block. Everything in an arena is freed at once when its owner goes out of scope, and a value that would outlive its region is rejected (rule R-Escape). An arena runs no destructors, so it holds only values that need none; `tracked_arena()` keeps a list and runs them.
- A function takes a region parameter in lowercase, `fn f<r>() -> Box<T> in r with Alloc in r`, to return a value in a region its caller chooses while using scratch regions of its own. A variant that holds nothing in a region, `Json::Null` or `Arg::Short('x')`, is in the region its position expects, so `fn parse<r>(…) -> Json in r with Alloc in r` returns it as it returns `Json::Array(items)`, and `let v: Json in r = Json::Null;` names its region.
- A handler for `Alloc` is an allocator: a quota, a counter, a pool over a buffer. `std::alloc::FixedBuffer(buf, 0)` serves allocations from a byte buffer, with no heap, so it is usable in `realtime` code.
- Destroying a box frees it, which needs the region's `Alloc` or `Free` in the row (`Alloc` includes `Free`); a function that only destroys what it is given asks for `Free` alone.

```weir
use std::alloc::{FixedBuffer};

struct Ir: forget {
    ops: Int,
}

fn parse(src: Int) -> Box<Int> with Alloc {
    Box::new(src)
}

fn compile<r>(src: Int) -> Box<Ir> in r with Alloc in r {
    let scratch = arena();
    let ast = with scratch { parse(src) };
    new Ir { ops: *ast *% 10 }
}

fn fixed(buf: &mut [u8]) -> Int within realtime with Process {
    with pool = FixedBuffer(buf, 0);
    let ir = new[pool] Ir { ops: 2 };
    let ops = ir.ops;
    forget ir;
    ops
}

fn main() -> Int with Alloc, Process {
    let out = arena();
    let ir = with out { compile(4) };
    let storage = [0u8; 64];
    ir.ops +% fixed(&mut storage[..])
}

//> outcome: value 42
//> trace:
```

## 8. Modules, `use` and packages

### 8.1 Modules and `use`

```ebnf
use    = "use" path_m [ "as" name ] ";"                          (* a module, then written `m::item` (or `alias::item`) *)
       | "use" path_m "::" ( name | Name ) [ "as" alias ] ";"    (* one item of a module *)
       | "use" path_m "::" "{" ( ( name | Name ) [ "as" alias ] ),* "}" ";" ;    (* several items, unqualified *)
alias  = name | Name ;                                           (* the name the import binds instead of the item's own *)
path_m = name ( "::" name )* ;                                    (* `a::b` is the file `a/b.weir` *)
qname  = [ path_m "::" ] ( name | Name ) ;                       (* an item, bare or through its module *)
```

A file is a module named by its file name: `util.weir` is module `util`, `net/http.weir` is `net::http`, and the file you run is the root module. `use` lines come first in a file. `use util;` and `use net::http;` let the file write `util::f()` and `http::port()`; `use a::b;` imports module `a::b` when the file `a/b.weir` exists, and otherwise item `b` of module `a`. The list form `use net::http::{port};` brings items into scope by their own names; an enum brought so brings its variants too, each where its bare name is unambiguous (§5.3), so `use token::{Tok};` lets the file write `Ident(n)` as well as `Tok::Ident(n)`. Paths start at the directory of the file you run, or at the package's root (§8.2); `std` as first segment is the standard library (§12), whatever the directory holds. Only `pub` items are visible outside their module, and a `pub fn`'s signature is all other modules are checked against. Modules may `use` each other in a cycle.

`as` renames an import, as in Rust: `use std::buf::{Buf as B};` binds `B` and only `B`, so the file writes `B::new()` and `x: B<u8>` wherever it would have written `Buf`, and a bare `Buf` there is ``S-Name`` as if nothing imported it; `use std::cmp::max as biggest;` renames one item, and `use std::buf as b;` a module, then written `b::Buf`. Two modules with items of one name can so both be imported: `use std::fs::{Reader as FileReader}; use std::json::{Reader};`. An enum imported by an alias still brings its variants by their own names. The alias is a name in the file's scope and nothing else: the program's Core W (`weir elaborate`) and its interface name the item by its own path, and a message names it as the file writes it, by the alias. An alias that takes a name the file already declares or imports is ``S-Name: `B` is already in scope``, at the alias, with a note at the other; a local shadows an alias as it shadows any item. There is no `as _`: no `use` is needed to call a trait's methods.

A qualified name works wherever a bare one does: in expressions and types, and wherever an effect, trait, handler or alias is named (`with fs::Fs`, `T: cmp::Ord`, `impl string::Display for P`, `handler H for m::E`). Its module is one the file's `use` lines bring in, written as imported (`fs::Fs` after `use std::fs;`) or by its whole path (`std::fs::Fs` after any `use` of `std::fs`), or one a path from `std` or from a dependency's name (§8.2) reaches: such a path, `std::env::args_len()` or `geo::area::square(2)`, loads the module its leading segments name with no `use`, as Rust's extern prelude does, though it imports no name, and the call still needs its callee's row (`with Env`). A path to a module in scope by neither is ``S-Name: no module `fs` is in scope here (`use std::fs;` brings it in, or write `std::fs::…`)``; one from `std` reaching no module is ``the standard library has no module `std::nosuch` ``. A file that declares or imports an item named `std` (or a dependency's name) makes each path from that root ambiguous, `S-Name` at the path: rename the item.

```weir shapes.weir
pub struct Rect: copy {
    pub w: Int,
    pub h: Int,
}

pub fn area(r: Rect) -> Int with Panic {
    r.w * r.h
}
```

```weir
use shapes;
use shapes::{Rect};

fn main() with Panic, Alloc, Stdout {
    let r = Rect { w: 6, h: 7 };
    let s = std::string::String::from_fmt(f"area {shapes::area(r)}");
    s.println();
}

//> area 42
//> outcome: value ()
//> trace:
```

### 8.2 Packages: `weir.pkg` and `weir.lock`

```ebnf
manifest = "package" name [ "app" ceiling ] [ "lib" ceiling ] ( unsafe_line | dep )* ;   (* one directive per line; `#` starts a comment *)
ceiling  = "with" "{" [ epath,* ] "}" ;
unsafe_line = "unsafe" path_m ;
dep      = "dep" name source [ "unsafe" ] [ ceiling ] ;
source   = "path" dir | "git" url "rev" commit ;                      (* the commit hash in full *)
epath    = Name | path_m "::" Name ;                                  (* an effect: a prelude one bare, else by path *)
```

A directory holding a `weir.pkg` is a package, and every `.weir` file under it belongs to it. A package's `use` paths start at its root, and its modules' paths start with its name.

- `unsafe <module>` permits `unsafe { … }` blocks (and `extern` declarations with a row) in that one module; anywhere else in the package they are the error `S-Unsafe`.
- `dep <alias> path <dir>` or `dep <alias> git <url> rev <commit>` names a dependency; `use <alias>::module::{…}` then reaches its `pub` items. A package reaches another only through a `dep` line.
- `with { … }` on a `dep` line is the dependency's *ceiling*: the effects that the code it lets you run may ask for. That is each `pub` function, and what runs without being called by name: the `drop` block of a type you can hold or destroy through its `pub` items, a private one in a field, a payload, a constant, a callback's argument or an answer too, an impl, a `pub` handler, the abort consumer of a `linear` struct (§3.12), a `Box<dyn Fn() with …>` it hands you, and a `pub` extern. Whatever asks for more is the error `R-Ceiling`, called or not, so a dependency cannot start doing I/O in an update without its user's manifest changing. An effect the dependency declares is admitted, since you choose its handler, but not what that effect includes. An impl of a standard trait is asked only for what the trait does not declare: `impl Display` needs no `Fmt`. The methods and impls of a type only in a private field are not asked for, since you cannot call them, and what it lets you hold of its own dependencies counts as its own. A trailing `unsafe` accepts a dependency that itself permits `unsafe` modules.
- `app with { … }` on the `package` line bounds the package's own *root grant*: the capabilities each `main` and `#[test]` takes, and the rows its externs declare. `lib with { … }` bounds what it lets others run, as a depender's ceiling would, and is the ceiling of a `dep` line that names the package and writes none. Either may be omitted: `package shop app with { Alloc, Stdout } lib with { Alloc }`. A function or root beyond them is `R-Ceiling`.
- Each module of a package keeps its `pub` signatures in a committed `.iface` file beside it, written by `weir interface --bless`; `weir check` fails when the code no longer fits it. Beside them stand the rows of what else others run, an entry without `pub` for each that has one: `drop Token__d__token[Env: Env, Stdout: Stdout]` says that destroying a `Token` reads the environment and prints. So an update that starts doing so shows in the review of that file, with or without a ceiling. While the program has another error, several such differences are one line of the report, and `--bless`, which such an error refuses, prints that error alone.
- `weir fetch` clones the git dependencies into the user's cache and writes `weir.lock`, one line per git package with the hash of its files; until then a `use` of one is `S-Module` ("not fetched; run `weir fetch`").

This session was run as written (`geometry` and `units` had their `.iface` files; `units` is a git repository):

```console
$ cat geometry/weir.pkg geometry/area.weir
package geometry
pub fn square(side: Int) -> Int with Panic {
    side * side
}
$ cat shop/weir.pkg
package shop
unsafe fast
dep geo path ../geometry with { Panic }
dep units git file:///srv/units rev 0c0d2cc9a1ebbc518da186ab92a8f1914d129aa2 with { Panic }
$ cat shop/fast.weir shop/main.weir
pub fn one() -> Int {
    unsafe { 1 }
}
use geo::area::{square};
use units::convert::{cm};
use fast;

fn main() -> Int with Panic {
    cm(square(3)) + fast::one()
}
$ cd shop && weir fetch
fetched units file:///srv/units rev 0c0d2cc9a1ebbc518da186ab92a8f1914d129aa2
wrote weir.lock
$ cat weir.lock
# weir.lock: the git packages of this package's dependency graph, written by `weir fetch`
units git file:///srv/units rev 0c0d2cc9a1ebbc518da186ab92a8f1914d129aa2 hash sha256:59feea46da10b78e802eb4fecab1fd54d5bde7cece96549250e092006753361c
$ weir interface --bless main.weir
wrote fast.iface
$ weir run main.weir
outcome: value 901
trace:
```

## 9. The prelude

What every program can name without a `use`.

### 9.1 Types

| type | what it is |
|---|---|
| `Int`, `i8`…`i64`, `isize`, `u8`…`u64`, `usize`, `f32`, `f64`, `Bool`, `Unit`, `Str` | the scalars (§2.1) |
| `(A, B)` … six components, `[T; N]`, `&[T]`, `&T`, `&mut T`, `fn(A) -> R` | §2.2–§2.4, §2.7 |
| `Box<T>`, `Rc<T>`, `Arc<T>` | owning pointers (§2.5) |
| `Option<T>` (`Some`, `None`), `Result<T, E>` (`Ok`, `Err`) | with their methods (§2.6) |
| `Atomic<T>`, `Mutex<T>` | shared cells: `atomic(v)` with `load`, `store`, `swap`, `fetch_add`, `compare_exchange`, …; `mutex(v)` with `m.with_lock(\|x\| …)` |
| `Ordering` (`Relaxed`, `Acquire`, `Release`, `AcqRel`, `SeqCst`) | an atomic operation's memory ordering |
| `Arena`, `Tracked<…>`, `Pool<…>`, `Ref<T>`, `Gen<T>` | region owners and the references into them (§7) |
| `Queue<T, kind>`, `Slots<T, kind>`, `Cont<T, kind>`, `Waker` | stored continuations, for schedulers (§6.5) |
| `Fd` | a raw file or socket descriptor: linear, closed explicitly; files and sockets reach code as `std::fs`'s and `std::net`'s typed handles, which own one |
| `Simd<T, N>`, `Mask<T, N>` | fixed-width vectors |
| `ExitCode { code: u8 }` | what `main` may return to set the process's status; `ExitCode::SUCCESS` is 0, `ExitCode::FAILURE` 1, `ExitCode::from(n)` any other |
| `Layout`, `Mem`, `Ptr<T>` | an allocator's request and block, a raw pointer (`unsafe`; `Ptr<T> in foreign` into memory C owns); deferred destruction is `std::retire::Reclaimer<T>` (§12) |

Also loaded for every program, though they are std modules: `Option`'s, `Result`'s, `char`'s and `Str`'s methods, `ExitCode`'s consts and `from` (`std::process`), tuples, `x.clone()` (`std::clone`), the comparison traits behind `==` and `<` (`std::cmp`), ranges and iterators (`std::iter`), and slices (`std::slice`). `Buf`, `String`, `HashMap` and the rest need a `use` (§12): naming `Buf` without one is ``S-Name: unknown type `Buf`; it is `std::buf::Buf`: add `use std::buf::{Buf};` ``, and so is a type, a struct literal, a `const` or a function of another module of the program that the file does not import, the message naming the module that declares it `pub`.

### 9.2 Effects, handlers and the bound

| effect | operations | from the root |
|---|---|---|
| `Panic` | `raise panic(m: Str) -> !` | yes: halts the program with the message and its place |
| `Throw<E>` (`Throw` is `Throw<Str>`) | `raise throw(e: E) -> !` | `Throw<Str>` only: ends the run as an unwind |
| `Alloc` (includes `Free`) | `fallible alloc(l: Layout) -> Mem`, `resize(m: &mut Mem, l: Layout)` | yes: the heap |
| `Free` | `free(m: Mem)` | yes |
| `Stdout`, `Stderr` | `write(s: Str)`, `write_bytes(b: &[u8])`, `try_write(b: &[u8]) -> Result<Unit, Int>` (pushes, and answers the errno of a failed write) | yes |
| `Stdin` | `read(b: &mut [u8]) -> Result<usize, Int>`, `read_line(…)` | yes |
| `Terminal` | `stdin()`, `stdout()`, `stderr()`, each `-> Bool`; `columns()`, `rows()`, each `-> usize` | yes: whether that stream is a terminal, never where the interpreter captures it; the size of the terminal, 0 where there is none |
| `Env` | `arg(i, b)`, `var(name, b)`, `var_at(i, b)`, `program(b)`, each `-> Result<usize, Int>` | yes |
| `Exit` | `raise exit(code: u8) -> !` | yes: ends the run with that status, unwinding |
| `Fatal` | `terminal fatal(m: Str) -> !` | yes |
| `Process` | `terminal abort() -> !` | yes |
| `Signal` | `store(m: Str)` | yes |
| `Threads` | `start()`; `name_errno(name)`, `pin_errno(cpus)`, `cpus_errno(b)`, `stack_size(bytes)`, `threads_refused()`, `cpu_quota()`, which `std::thread` puts in a program's types | yes: the authority to run `par` blocks and thread pools |
| `Lock` | `with_lock(…)`, behind `m.with_lock(\|x\| …)` | yes |
| `Sys`, `Reactor`, `Loopback` | none: the authority for blocking device calls, for the event loop, and for the simulated network and disk | yes |
| `Cpu` | `sse42()`, `avx2()`, `bmi2()`, `avx512()`, each `-> Bool` | yes: what the CPU running the program has; only the root implements it |
| `Isa` | `level() -> IsaLevel` (`Baseline`, `X86V2`, `X86V3`, `X86V4`), the level the holder is compiled for, a constant of each instance natively, the widest `WEIR_CPU` names under the interpreter: a kernel matches it to choose its algorithm by level (docs/systems.md §18.4 "A kernel chosen by level"); a function declaring `Isa` has an instance per level it is called at | no: `with Widest { kernel(b) }`, which asks no `Cpu` and never halts, runs `kernel` at the widest level the CPU has (x86-64-v3, x86-64-v2 or the build's baseline; `WEIR_CPU` narrows it), and a feature's capability, which includes `Isa`, at that feature's |
| `Sse42` (includes `Isa`), `Avx2` (includes `Sse42`), `Bmi2`, `Avx512` (includes `Avx2`) | `level()` where it includes `Isa`; the capability is the proof that the CPU has the feature, each its x86-64 level's whole set (`Sse42` with POPCNT, `Avx2` with FMA, F16C and MOVBE, `Bmi2` with LZCNT); a function declaring one is compiled with it | no: `with HasAvx2 { … }` (and `HasSse42`, `HasBmi2`, `HasAvx512`), which asks `Cpu` and halts where the CPU lacks it, so test first: `if Cpu.avx2() { with HasAvx2 { fast(xs) } } else { slow(xs) }` |
| `Io` | `once readable()` | no: `WorkStealing` or `LocalExecutor` |

The prelude's handlers: `PanicIsFatal` and `RtFailsafe` for `Panic` (the second for `realtime` code, §6.7); `LocalExecutor` and `WorkStealing` for `Io` (tasks resumed on their own thread, or on any worker). Tasks are std's: `std::task::Pool` serves `Tasks` (`spawn(f)`, the `with` block waiting for them) and `Scope` forks a group the block's end joins (`with Scope(open()) { fork(…) }`). A task may run on another thread, so it handles its own errors: a `?` or `throw` in it whose handler is outside it is an error (R-Spawn), fixed by catching inside (`spawn(|| { let r = catch(|| work()); … })`); only cancellation reaches past it. A `par` branch is a thread and likewise takes no abort past itself (R-Par). The limit is `realtime = ground { halt } edges { A }` (§6.7).

### 9.3 Functions

The prelude's built-in functions are called like any other and need no `use`; `std::prelude`'s page of std's reference (`weir doc --std`) documents each, with the built-in types and the prelude's effects and handlers (§10). The ones ordinary programs use:

| group | functions |
|---|---|
| tracing and tests | `event(m)` appends to the run's trace; `coin()` and `choice(n)` are choice points that `weir explore` runs every answer of |
| pointers | `Box::new(v)`, `Box::into_inner(b)` (the value moved out, the box freed), `rc(v)`, `rc_clone(&r)`, `arc(v)`, `arc_clone(&a)`, `replace(&mut place, v)` (stores `v`, returns the old value), `swap(&mut a, &mut b)` (exchanges two places' values) |
| regions | `arena()`, `tracked_arena()`, `pool()`, `alloc_ref(owner, v)` |
| shared cells | `atomic(v)`, `mutex(v)`, `fence(ord)`, `spin_loop()` |
| cache hints | `prefetch(&x)`, `prefetch_write(&mut x)` (or of a raw pointer): fetch the line holding `x` into every cache level before it is read or written; they access nothing |
| executors | `slots()`, the task table an executor takes (`with Pool(slots(), 2, atomic(false)) { … }`); the tables' and continuation queues' own operations, which only an executor's clauses call, are `std::sched`'s (§10) |
| options and panics | `unwrap(o)`, `expect(o, m)` (also as methods); `panic_detail(m, detail)` panics with `m`, and when nothing handles the panic the halt reads `m: <detail>` (`detail` a `&[u8]`, its first 4096 bytes as text) |
| numbers | the conversions of §3.5 and the integer and float methods (`checked_add`, `saturating_sub`, `count_ones`, `leading_zeros`, `rotate_left`, `carryless_mul` (unsigned only), `abs`, `sqrt`, `floor`, `min`, `max`, `is_nan`, `to_bits`, …); the rest of Rust's (`pow`, `rem_euclid`, `isqrt`, `sin`, `ln`, …) are `std::num`'s and `std::math`'s (§12) |
| bytes | `b.len()`, `b.get(i)` (an `Option<&u8>`, as every slice's), `b.set(i, v)`, `b.copy_from_slice(src)`, `b.align_offset(n)` (the bytes to the next address that is a multiple of `n`, below `n`: where aligned loads may start, never part of a result, core.md R-Bytes *Alignment*), `load_le::<T>(b, at)`, `load_be`, `store_le(b, at, v)`, `store_be` (`T` a fixed-width integer or a `Simd<τ, N>`, lanes in the window's byte order); `Simd::<u8, N>::load(b, i)`/`Simd::store(b, i, v)` over a byte view are `load_le`/`store_le`; `v.bitcast::<Simd<U, M>>()` rereads a vector's bytes, little-endian, at another lane type of the same size, `idx.lookup16(t)` looks each index's low nibble up in a 16-lane table or in `t`'s 16 lanes beside it, and `a.madd(b)` (two `Simd<i16, N>`, wrapping into `i32`) and `a.saturating_madd(b)` (`Simd<u8, N>` by `Simd<i8, N>`, clamped to `i16`) add each pair of adjacent lanes' products into one lane twice as wide |

The built-ins that serve executors (`std::sched`: `queue`, `push`, `task`, the `slot_…` family), device drivers (`std::device`: `sys_run`, the `op_…` device operations) and `unsafe` code (`std::raw`: `ptr_read`, `alloc_raw`, …) need their home's `use`, and the vector types' operations are `std::simd`'s methods (§10). A function of yours with a built-in's name replaces the built-in where it is in scope (§10). `alloc_raw::<T>(n, 64)` takes an optional alignment, a literal or `usize` `const` power of two from `T`'s alignment up to 4096, and places the block on that boundary (a cache line, a page); `realloc_raw(p, n, m, 64)` and `resize_raw(p, n, m, 64)` restate it, and `weir run` reports one that leaves it out (core.md W-Align clause 5).

### 9.4 What the root supplies to `main`

`fn main()` takes no parameters and returns a value, which `weir run` prints, or an `ExitCode`. Its row may name only the effects marked "from the root" above: `Panic`, `Throw` (as `Throw<Str>`), `Alloc`, `Free`, `Stdout`, `Stderr`, `Stdin`, `Terminal`, `Env`, `Exit`, `Fatal`, `Process`, `Signal`, `Threads`, `Lock`, `Sys`, `Reactor`, `Loopback` and `Cpu`. Anything else is an error (``W-Root: the root supplies no handler for `Io` ``) and is obtained by installing a handler: your own effects, `Io`, `Throw<E>` for another `E`, a CPU feature such as `Avx2`, and std's `Clock`, `Random`, `Tasks`, `Net` and `Fs`, whose handlers are built over the root's. Nothing reaches the outside world except through these, so `main`'s row is the list of what the whole program can do.

```weir
fn main() -> ExitCode with Stdout, Stderr, Exit {
    Stdout.write("to stdout\n");
    Stderr.write("to stderr\n");
    if coin() { exit(9) }
    ExitCode::from(3)
}

//> to stdout
//> outcome: exit 3
//> trace: stderr:to stderr
```

### 9.5 Atomics and mutexes

Two prelude cells let tasks and threads share a value: they are reached through `&`, so a closure handed to `spawn` or a `par` branch captures them by reference, and the checker allows the writes they make through that shared borrow.

- `atomic(v)` makes an `Atomic<T>`, `T` an integer type, `Bool` or a raw pointer. Its methods: `load(ord)`, `store(v, ord)`, `swap(v, ord)`, `fetch_add`, `fetch_sub`, `fetch_and`, `fetch_or`, `fetch_xor`, `fetch_max` and `fetch_min` (each `(v, ord)`, answering the value before), and `compare_exchange(expected, new, success, failure)` (answering `Ok(previous)` when the cell held `expected` and now holds `new`, else `Err(current)`); `atomic_into_inner(a)` consumes an owned cell and gives what it holds. Every ordering is one of the constants `Relaxed`, `Acquire`, `Release`, `AcqRel` and `SeqCst`, and each operation admits the ones Rust's does (`load` no `Release` or `AcqRel`, `store` no `Acquire` or `AcqRel`; core.md R-AtomicOrd). `fence(ord)` orders memory without a cell; `spin_loop()` hints a busy wait.
- `mutex(v)` makes a `Mutex<T>` of any `T`. Its payload is reached only inside `m.with_lock(|x| …)`: the closure gets `&mut T` while the lock is held, and its value is `with_lock`'s. Taking the lock is an operation of the root's `Lock` effect, so the function's row names `Lock`. A `Mutex` is not indexed or read directly: `m.with_lock(|a| a[0])`, not `m[0]`.

```weir
use std::task::{Pool};

fn main() -> Int with Alloc, Lock, Reactor, Sys, Threads {
    let hits = atomic(0);
    let total = mutex(0);
    with Pool(slots(), 2, atomic(false)) {
        for i in 1..4 {
            spawn(|| {
                let _ = hits.fetch_add(1, SeqCst);
                total.with_lock(|t| { *t = *t +% i });
            });
        }
    };
    let sum = total.with_lock(|t| *t);
    hits.load(SeqCst) *% 100 +% sum
}

//> outcome: value 306
//> trace:
```

A read-modify-write that no single operation does is a `compare_exchange` loop: it fails, answering the current value, when another thread changed the cell between the load and the exchange.

```weir
fn raise_to(c: &Atomic<Int>, v: Int) {
    let cur = c.load(Relaxed);
    loop {
        if cur >= v { break }
        match c.compare_exchange(cur, v, AcqRel, Relaxed) {
            Ok(_) => break,
            Err(now) => cur = now,
        }
    }
}

fn main() -> Int {
    let best = atomic(3);
    raise_to(&best, 7);
    raise_to(&best, 5);
    best.load(Acquire)
}

//> outcome: value 7
//> trace:
```

## 10. Built-ins and their homes

The compiler implements a set of functions, methods and types (docs/syntax.md "Built-ins" gives their Core W rules). Std declares each with `#[builtin]` in a home module (surface.md §3 "Built-in declarations"), whose page of std's reference (`weir doc --std`, its search included) documents it, and where a built-in function lives decides how a program names it:

| home | holds | named |
|---|---|---|
| `std::prelude` | the types of §9.1, the prelude's effects and handlers (§9.2), and the functions of §9.3: `rc` `rc_clone` `arc` `arc_clone` `replace` `swap` `coin` `choice` `unwrap` `expect` `panic_bounds` `panic_detail` `atomic` `mutex` `fence` `compiler_fence` `spin_loop` `prefetch` `prefetch_write` `select_unpredictable` `arena` `tracked_arena` `pool` `alloc_ref` `leak_ref` `gen_new` `gen_get` `gen_set` `gen_free` `gen_live` `size_of` `align_of` `slots` `load_le` `load_be` `store_le` `store_be` `str_load_le` `str_load_be`; the methods of `Atomic`, `Mutex`, the region owners and byte views | bare |
| `std::sched` | what an executor's clauses call: `queue` `push` `pop` `drop_empty` `task` `task_in` `migrate` and the `slot_…` family (`slot_new`, `slot_park`, `slot_next`, `slot_submit`, …), with the types `Slots`, `Queue`, `Cont` and `Waker` | `use std::sched::{slot_next};` or `std::sched::slot_next(…)` |
| `std::device` | the device operations `op_…` and what runs them, `sys_run` `sys_try` `sys_run_in` (and `std::sched`'s `slot_submit`); the simulated disk's `disk_unsynced` `disk_settle` `disk_lose`; the type `Fd` | `use std::device::{sys_run, op_now};` |
| `std::raw` | raw memory, for `unsafe` code: `alloc_raw` `resize_raw` `realloc_raw` `free_raw` `destroy_raw`, the `ptr_…` family, `slice_ptr` `bytes_storage` `mem_ptr` `mem_into_ptr` `mem_from_ptr` `layout_of` `layout_array` `layout_new`, with the types `Ptr`, `Mem` and `Layout` | `use std::raw::{ptr_read};` |
| `std::simd` | the vector types `Simd` and `Mask` and their methods | no `use`: methods |
| `std::num`, `std::math`, `std::str`, `std::option` | the built-in methods of the integers, the floats, `Str` and `Option`, beside std's own | no `use`: methods |

Every other built-in is reached only through a form, and documented with its type: the operators (`+` is `add`, or `add_proved` where facts prove it in range; `&` is `bit_and`; `+` on floats is `fadd`), indexing and slicing of arrays and byte views (`a[i]`, `&b[lo..hi]`), array literals `[x; n]`, the methods (`x.checked_add(1)`, `x.count_ones()`, `x.wrap::<u8>()`, `f.sqrt()`, `a.load(SeqCst)`, `m.with_lock(…)`, `b.len()`, `s.byte(i)`, `v.lane(k)`) and the paths (`u8::from(x)`, `u8::try_from(x)`, `f64::from_bits(u)`, `char::from_u32_unchecked(u)`, `Box::new(v)`, `Box::into_inner(b)`, `Simd::splat(x)`). A call of such a built-in's Core W name (`add(a, b)`, `atomic_load(&a, SeqCst)`) is `S-Name`.

An op of an effect of yours may have a built-in's name too: where the row brings the effect, `slots()` with as many arguments as the op takes is the op. A function of yours may have a built-in's name: `fn add`, `fn push`, `fn replace` are accepted. In the module that declares it, and in each module that imports it, a call by that name is your function; a home's built-in is not in scope there without its `use` anyway, and a prelude one is shadowed nowhere else. The operators and methods that stand for a built-in still reach it, whatever you declare: below, `1 + 1` and `5.checked_add(1)` are the built-ins although `add` and `checked_add` are the program's. A method, a field, a local, a parameter or a variant may have any of these names too.

Two call names are reserved, because they are expression forms written as calls: `event` and `abort` name no function and no local (``S-Name: `event` is a built-in expression form; it cannot name a function``). `main`, and the prelude's types and variants (`Some`, `None`, `Ok`, `Err`), are taken as any declared name is.

```weir math.weir
pub fn add(a: Int, b: Int) -> Int {
    a *% b *% 1000
}
```

```weir
use math::{add};

fn checked_add(a: Int) -> Int {
    a
}

fn main() -> Int with Panic {
    let o = 5.checked_add(1) ?? 0;
    add(1, 2) + o + checked_add(3) + (1 + 1)
}

//> outcome: value 2011
//> trace:
```

## 11. Diagnostics

Every error starts with a header `error[Rule]: message`, then `--> file:line:col` and the source line under it with `^` beneath the code it is about; its rule name is stable. A long message heads with its first sentence and gives the rest under the source line. Two kinds of entry may follow it (`weir check --format short` prints each on one line, `file:line:col: error[Rule]: message` and `file:line:col: note: …`, docs/commands.md "Output"):

- `note: …` gives a fact the error rests on, with the position and line it is about: where a value was moved (``note: `b` was moved here``), where a loan was taken and ended, what a hole expects.
- `help: …` names a fix, followed by the line as the fix leaves it when the fix edits one line: ``help: add `Panic` to the row of `area` ``. The text output prints every fix but the guards of an R-Edge (§3.12), whose error is where the guard goes: a guard is a choice of cleanup policy, so the error names the value to guard and no `help:` line picks one for you. An R-Bound at a call whose cause is such a value in the callee's body leads with it (``` `write_file` holds linear `dir: Fd` across an abort that the `Throw<ErrorKind>` capability supplied for `Throw` unwinds past (`throw: raise`): guard it with `… on_abort { … }` where it may abort, or consume it before; else `write_file` requires `Throw.throw: terminal` ```) and prints the guards as `help:` lines at that body site, still suggestions. One that misses `shared` for a token the callee holds across a migration (R-Migrate) lists what admits it, cheapest first: wrapping the call in `std::result::catch(|| …)` for a `Throw`, declaring the supplying handler `shared` (`handler Fail(…): shared for Throw<ErrorKind> { … }`) where that would make its token portable (it has fields, writes none plainly and is given only portable tokens; otherwise the error names the cause, such as a non-portable token the handler is given and that token's handler), and, for a private callee whose row admits a migrating handler only by saying `migrates` (or by its effect's `default`, as a bare `Fs` does), writing the atom without it (`Fs local`).

One run reports the errors of every phase. An `S-` error keeps its program from running, but the `W-` and `R-` errors of the items it does not touch are reported beside it: an error in a function's body leaves that function's signature for its callers, which are still checked, while an error in a declaration (a signature, a struct, an enum, a trait, or an `S-Cap`, whose fix is in the row) silences the items that name that declaration, never reporting an error that only its absence causes. An `S-Parse` or `S-Module` error still stops everything after it. surface.md §1 "Errors of every phase" gives the procedure.

`weir check --format json` prints the same diagnostics with every fix as edits, the guards included, and an editor running `weir lsp` offers them as quick fixes. The prefix of a rule says which layer reports it:

- **`S-`** rules belong to the surface language: syntax, names, modules, which capability an operation binds to, and what cannot be translated. They are specified in docs/surface.md.
- **`W-`** rules are well-formedness: types, moves, arity, `main`'s row. docs/core.md §3.8.
- **`R-`** rules are the checker's guarantees: effects, cleanup, lifetimes, arithmetic facts, threads. docs/core.md §3, in the subsection given below.

A warning (`warning[S-…]`) reports code that does nothing, or an `if let` or `match` that writes out `Option::map` (`S-ManualMap`), and changes nothing else: the program is accepted, elaborated and run as it would be without it (design decision 91). Beside `S-Match`'s arm no value reaches, six warnings judge the program's own files, never std's or a dependency's, as Rust's `unused_variables`, `unused_imports`, `unused_mut` and `dead_code` do: a binder nothing reads or code only assigns (`S-UnusedVar`; a name starting with `_` is never reported), a name a `use` binds that the file never names (`S-UnusedImport`), a handler field declared `mut` that no clause writes or borrows `&mut` (`S-UnusedMut`), a private item that `main`, no `pub` item, `#[test]`, `const _`, trait impl or `canon` declaration reaches (`S-UnusedItem`, reported only of an accepted program, since the item a rejected one leaves unreached may be what fixing it calls); the fifth has no counterpart in Rust, a `with H` around a callback's call that never reaches `H` (`S-UnusedHandler`). The first three carry a machine-applicable fix (rename `_x`, delete the import, delete `mut`); no attribute silences a warning.

| rule | you see it when | specified in |
|---|---|---|
| `S-Parse` | the text is not Weir syntax (including `let mut`, `x as T`, `x <<= 1`, a `'c'` literal) | surface.md §12 |
| `S-Name` | a name is unknown, private, ambiguous, reserved (`event`, `abort`, §10) or contains `__` | surface.md §12 |
| `S-Cap` | an operation or a callee needs an effect that neither the row nor a `with` around it provides | surface.md §7 |
| `S-Type` | a type cannot be inferred ("annotate"), a form has no meaning at that type, or the `else` of a `let … else` does not diverge | surface.md §8, §12 |
| `S-Match` | a `match` or pattern misses a value, or has an arm nothing reaches | surface.md §5 |
| `S-Coherence` | two impls of a trait overlap, or an impl is outside the trait's and the type's modules | surface.md §10 |
| `S-Module` | a `use`d module cannot be found, or a dependency is not declared or fetched | surface.md §11 |
| `S-Unsafe` | `unsafe` appears in a module its package's `weir.pkg` does not permit | surface.md §11 |
| `S-Test` | `#[test]` is on something that is not a private, parameterless, `Unit` function | surface.md §3 |
| `S-Inline` | an inline hint is on something native code compiles no call of its own for (a struct, a trait method with no body), on an `extern`, whose body stands for foreign code a build may link in its place, so a hint could mean something in one build and nothing in another, is written twice, or has another argument than `always` or `never` (§5.10) | surface.md §3 |
| `S-Forward` | a handler's `..c` passes on an operation that cannot be (a callback or `held` parameter, a result borrowed from its handler's state), or nothing at all | surface.md §3 |
| `S-EffectGeneric` | an effect-generic handler has state, `finally`, a `..E`, `-> T` or a clause other than one `_`, or `with H::<X>` names no effect or one with an operation the clause cannot handle (§6.8) | surface.md §3 |
| `S-UnusedVar` | a warning: a binder nothing reads, or code only assigns (`let x = 1;` never read); write `_x` when that is meant | surface.md §12 |
| `S-UnusedImport` | a warning: a `use` binds a name its file never names | surface.md §12 |
| `S-UnusedMut` | a warning: a handler field declared `mut` that no clause or `finally` writes or borrows `&mut` | surface.md §12 |
| `S-UnusedItem` | a warning: a private item that `main`, no `pub` item, test, `const _`, trait impl or `canon` declaration reaches | surface.md §12 |
| `S-UnusedHandler` | a warning: a `with H` around a callback's call that never reaches `H`: a callback performs where it was written | surface.md §12 |
| `S-ManualMap` | a warning: an `if let` or `match` on an `Option` writes out `Option::map` | surface.md §12 |
| `W-Type` | an expression has another type than its place expects | core.md §3.8 |
| `W-Move` | a value is used after it was moved | core.md §3.8 |
| `W-Name` | a name is declared twice, or is no value in scope | core.md §3.8 |
| `W-Arity` | a call has the wrong number of arguments | core.md §3.8 |
| `W-Root` | `main`'s row names an effect the root does not supply (§9.4) | core.md §3.8 |
| `W-Exit` | `break` or `continue` is outside a loop | core.md §3.8 |
| `W-Hole` | the program has an unfilled hole `?name`; the notes give its expected type and what is in scope | core.md §3.8 |
| `W-Const` | a `const` has a type a constant cannot have (§5.10) | core.md §3.8 |
| `R-OverflowFact` | arithmetic that may trap has no `Panic` in the row and no proof that it cannot (§3.1) | core.md §3.7 |
| `R-EntryFact` | an index, or a call of a function with `requires`, is not proved by the facts at that point (§3.7) | core.md §3.7 |
| `R-EnsureFact` | a return of a function, or of a clause of an op with `ensures`, does not establish its result facts (§5.1) | core.md §3.7 |
| `R-Convert` | `D::from(x)` could lose information (§3.5) | core.md §3.7 |
| `R-Linear` | a `linear` value is not consumed on some path | core.md §3.4 |
| `R-Edge` | an operation may abort while a `linear` value is live and unguarded (§3.12) | core.md §3.1 |
| `R-Escape` | a reference, closure or box would outlive what it borrows or the region it is in | core.md §3.3 |
| `R-Loan` | a place is used while a conflicting borrow of it is live | core.md §3.2 |
| `R-Bound` | a handler does not satisfy what the function it is passed to needs of that capability; the message quotes the reason inside the function | core.md §3.7 |
| `R-TypeBound` | generic code destroys a `T` whose bound does not say how (`drops {…}`, §5.9) | core.md §3.7 |
| `R-Invariant` | a write or literal may break a struct's `invariant` | core.md §3.7 |
| `R-Residual`, `R-BoundSupply` | code within a limit such as `realtime` does, or is given, something outside it (§6.7) | core.md §3.7 |
| `R-Spawn`, `R-Migrate` | a task that may run on, or move to, another thread shares or holds something that is not thread-safe (§6.6) | core.md §3.6 |
| `R-Interface`, `R-Ceiling` | a package's code no longer fits its committed `.iface`, or a dependency asks for an effect outside its ceiling (§8.2) | core.md §3.7, §3.9 |

A run has its own vocabulary: `outcome: value v`, `outcome: unwind "m"` (an uncaught `Throw`), `outcome: halt "m"` (a panic or a `terminal` operation), `outcome: exit n`, and `outcome: inconclusive (…)` when the interpreter's budget ran out. docs/commands.md lists every command, flag and exit code. A program with several errors reports them all, each with its notes:

```weir
fn area(w: Int, h: Int) -> Int {
    w *% h
}

fn main() -> Int with Alloc {
    let b = Box::new(area(2));
    let c = b;
    *b +% *c
}

//> error[W-Arity]: `area` takes 2 arguments, 1 given
//>  --> main.weir:6:22
//>   |
//> 6 |     let b = Box::new(area(2));
//>   |                      ^^^^^^^
//>
//> error[W-Move]: use of moved value `b`
//>  --> main.weir:8:6
//>   |
//> 8 |     *b +% *c
//>   |      ^
//> note: `b` was moved here
//>  --> main.weir:7:13
//>   |
//> 7 |     let c = b;
//>   |             ^
```

An error whose fix is one edit names it:

```weir
fn area(w: Int, h: Int) -> Int {
    w * h
}

fn main() -> Int with Panic {
    area(2, 3)
}

//> error[S-Cap]: no `Panic` capability in scope; `*%` needs no `Panic`
//>  --> main.weir:2:5
//>   |
//> 2 |     w * h
//>   |     ^^^^^
//> help: add `Panic` to the row of `area`
//>   |
//> 1 | fn area(w: Int, h: Int) -> Int with Panic {
//>   |                                +++++++++++
```

## 12. The standard library

`std` is built into `weir`: `use std::<module>::{…};` loads it from any file. `weir doc std::map`, `weir doc HashMap::insert` and `weir doc --search <word>..` look one thing up in it, and `weir doc --std --out <dir>` writes its full reference (every `pub` item with its signature, documentation and committed interface) as Markdown and HTML into `<dir>`.

| module | what it holds |
|---|---|
| `std::alloc` | `FixedBuffer`, an allocator over a byte buffer; over the `Alloc` around them, `Quota(n)`, which grants `n` bytes in all and ends its `with` with `None` at the first request past them, `Counting(&mut allocated)`, which counts the blocks asked for and given back (how a test asserts that code allocates nothing), and `FailAfter(n)`, which grants `n` allocations and refuses the next; and `bump_alloc`, the step for writing a bump allocator |
| `std::cli` | a command line as a struct, read by its field types: `impl Args for T = DeriveArgs;` (`DeriveCommands` for an enum of subcommands), `Options` its table of `flag(name, help)`, `opt(name, value, help)`, `arg(name, value, help)` and `cmd(name, help)` lines, `.short('j')`, `.only('j')` for a short name alone, `.or(default)`, `.alone(value)`; `FromArg` and `value_with(f)` for a type of the program's own, `DeriveChoice` for an enum of names; `from_env(name, about)` for `main`, `parse(name, about, &["-j4"])` for a test, a `Result<T, Stop>` whose `Stop` is the text a user would read and the status, and what of the line was wrong, for a program with words of its own; `misuse(&opts, name, why)`; `help(usage, &opts)`, a usage text for a program that uses the `Parser` |
| `std::args` | the layer beneath: `Parser`, a pull parser over byte arguments (lexopt's design: `new(args)` or `from_env()`, `next()` answering `Short(c)`, `Long(name)` and `Value(bytes)`, `value()`, `optional_value()`, `value_i64`, `value_u64`, `value_usize`, `value_string`, `value_with(f)`; `-abc`, `-j4`, `-j=4`, `--jobs=4`, `--`, `-`), `Arg::is('j', "jobs")`, `Arg::unexpected()`, `Error` (copy, its `Display` the conventional message), `Excerpt`, each `Debug` (`Long(b"jobs")`, `MissingValue(b"--jobs")`); `word(b, done)` and `short_at(b, i)`, what one argument is; `parse_arg` and `parse_arg_or(i, parse, default)`, one positional argument with no allocation |
| `std::base64` | base64 (RFC 4648) in the standard and URL-safe alphabets: `Alphabet` (`Standard`, `UrlSafe`) with `encode` and `decode` appending to a `Buf<u8>` in any region, `encode_slice` and `decode_slice` into a caller's bytes, `decode_in_place`, `encoded_len`, `decoded_len`; `Encoder` and `Decoder` (`a.encoder()`, `a.decoder()`; `update`, `finish`) for input that comes in pieces; `DecodeError`, where and why a text is no encoding (strict, RFC 4648 §3.5) |
| `std::btree` | `BTreeMap<K, V>` and `BTreeSet<K>`, ordered by `Ord` (Rust's), in any region: `insert`, `get`, `get_mut`, `get_key_value`, `contains_key`, `remove`, `remove_entry`, `first_key_value`, `last_key_value`, `pop_first`, `pop_first_if`, `pop_last`, `retain`, `extend`, `from_iter`, `append` and `split_off` (a refused allocation leaves both maps), `clear`, `iter` (`(&K, &V)` in key order), `keys`, `values`, `range` between two `Bound`s (`Included`, `Excluded`, `Unbounded`; empty when the start lies past the end, where Rust panics), each from both ends (`rev`; `next_back` of a range is the last entry before a key), `iter_mut`, `range_mut` and `values_mut` (lending cursors), `into_iter` (by value, in key order), `for_each`, `for_each_mut`, `clone`, `==`, `cmp` (lexicographic), `Default` (empty), `Debug` as `{k: v}`; Rust's `entry` as `std::map`'s three, `get_or_insert`, `get_or_insert_with` and `get_or_insert_from`, each one descent answering `&mut V`; `get_by`, `get_mut_by`, `get_key_value_by` and `remove_entry_by` look a key up by a comparator that captures the target; `get_view`, `get_mut_view`, `get_key_value_view`, `contains_view`, `remove_view` and `remove_entry_view` by the key's borrowed form (`std::cmp::OrdView`; `m.get_view(b"ada")` of `String` keys, no `String` made), where Rust uses `K: Borrow<Q>`; the set's `contains`, `first`, `last`, `take`, `is_subset`, `is_superset`, `is_disjoint`, and `union`, `intersection`, `difference`, `symmetric_difference` as ordered merges; `check`, the tree's structural invariants and rebalancing counts (`BTreeStats`), for tests. Lookup, insert and remove are O(log n) |
| `std::buf` | `Buf<T>`, the growable buffer (Rust's `Vec`), every method serving the region the buffer is in (`Buf<T> in heap` with `Alloc in heap`; `resize` alone the caller's): `push`, `push_mut`, `pop`, `is_empty`, indexing, `first`, `last` (and `_mut`), `from_slice`, `extend_from_slice`, `extend` (from an `Iterator`), `from_iter`, `append`, `append_from` (the tail of another buffer, moved), `split_off`, `resize`, `resize_with`, `fill`, the edits of a range `remove_range`, `replace_range` (by a slice of `copy` elements), `swap_range` (by another buffer's elements, which it leaves the range's) and `extend_from_within`, `rotate_left`, `rotate_right`, `reverse`, `reserve`, `reserve_exact`, `shrink_to`, `shrink_to_fit`, those that never allocate and hand back what does not fit, `try_push`, `try_insert`, `try_append`, `try_extend_from_slice`, `try_replace_range`, `try_resize`, `is_sorted`, `is_sorted_by`, `binary_search`, `binary_search_by`, `binary_search_by_key`, `retain`, `retain_mut`, `drain_if` (an iterator of what it takes out), `dedup`, `dedup_by`, `dedup_by_key`, `contains`, `starts_with`, `ends_with`, `clone`, `iter` and `into_iter` (the elements by value, in O(1)), both double-ended, and every function of `std::slice` it declares no method for (`v.sort()`, `v.sort_unstable()`, `v.chunks(n)`, …, on `&mut v[..]`); a `Buf<u8>`'s `as_bytes`, `extend_zeroed` |
| `std::bytes` | the methods of a byte view, each a function over a `&[u8]` (`&mut [u8]`) that `b.m(…)` calls on a `&[u8]`, a `[u8; N]`, a range `b[lo..hi]`, and a `Buf<u8>` declaring no method `m`, for a name `std::slice` does not declare, with no `use`: searching (`find`, `rfind`, `count` of non-overlapping occurrences, `find_byte`, `rfind_byte`, `find_any` of a set; `std::scan`'s vector search under each, each O(n + m) at worst; `Finder::new(needle)` keeps what a search works out from its needle, for `find`, `find_from`, `rfind` and `find_iter`, the places of every match; the subsequence test is the function `contains(b, p)`, no method, as `b.contains(&x)` is the slice's element test), affixes (`strip_prefix`, `strip_suffix`, `starts_with`, `ends_with`), splitting (`split`, `splitn`, `split_str` and `splitn_str` on a multi-byte separator, `lines`: lending cursors, `std::lend`; `split_once`, `rsplit_once`, `split_once_str`, `rsplit_once_str`; `split_inclusive`, each run with the separator that ends it; `split_ascii_whitespace`), trimming (ASCII white space, or by a predicate: `trim_with`, `trim_start_with`, `trim_end_with`), building into a `Buf<u8>` of any region (`to_buf`, `repeat`, `replace`; `replace_into(&mut out, b, …)`), ASCII classes and case over `&[u8]` and one byte (`is_ascii`, `is_printable`, `is_ascii_digit`, …, `is_ascii_hexdigit`, `is_ascii_punctuation`, `is_ascii_graphic`, `is_ascii_control`, `make_ascii_lowercase`, `to_ascii_uppercase`, `eq_ignore_ascii_case`); digits of any base (`digit_value`, `hex_digit`, `parse_uint_radix`); integers parsed from bytes at every width (`parse_int`, `parse_i8` … `parse_i64`, `parse_isize`, `parse_u8` … `parse_u64`, `parse_usize`: `Err(Overflow)`, never a wrapped value; `ParseIntError`: `Empty`, `InvalidDigit(i)`, `Overflow`), formatted into them without allocating (`fmt_int`, `fmt_uint`, `fmt_hex`) and appended to a `Buf<u8>` of any region (`put_int`, `put_uint`, `put_hex` with a zero-padded width, Rust's `{:02x}`: functions, `put_uint(&mut out, n)`); floats parsed correctly rounded, any number of digits, as Rust's `from_str` (`parse_f64`, `parse_f32`; `ParseFloatError`: `EmptyInput`, `Invalid`), and the float nearest `w · 10^q` for a reader that scans its own number grammar (`f64_from_decimal`, `f32_from_decimal`) |
| `std::calendar` | calendar time, what Rust leaves to chrono or jiff (`std::time` is Rust's: `Clock`, `WallClock`, `Duration`, `Instant`): `Timestamp` (Unix seconds and nanoseconds, UTC, every whole day of `i64` seconds; `now()` over the `WallClock` in the row, `parse_rfc3339`, `parse_http_date(b, now)` of all three RFC 9110 forms, `http_date` (an `HttpDate`, which displays as RFC 9110's preferred form), `to_date_time`, `duration_since`), `Date` (`new` answering `None` for 2023-02-29, `from_unix_days`, `weekday`, `day_of_year`, `short_month_name`), `Time`, `DateTime`, `Offset` (`parse` of `-05:00` and `-0500`, `compact` for the second), `OffsetDateTime` (a `Timestamp` with its `Offset`: `parse_rfc3339` keeps the offset, `date` and `time` as the clock there shows them), `Weekday`, `is_leap_year`, `days_in_month`; each `Display` as RFC 3339, each with `append_to` a `Buf<u8>` in any region |
| `std::cell` | `OnceCell<T>`, set once and read from any thread, or made by the first task that asks (`get_or_init(f)`: one initializer runs, the others park until it stores; an aborted one leaves the cell empty for the next); `CachePadded<T>` |
| `std::char` | the methods of `char`: digits, `len_utf8`, `encode_utf8`, `len_utf16`, the ASCII classes and case mappings, `is_control` (general category `Cc`, as Rust's), and `std::unicode`'s properties and case mappings as methods (`c.is_alphabetic()`, `c.to_uppercase()`) |
| `std::clone` | the trait `Clone` and its derive `DeriveClone`; a type declared `copy` is `Clone` by the copy, with no impl to write (§5.8); `x.clone()` allocates with the `Alloc` serving the region `x`'s type names (`in heap`, `in r`), else the caller's; a struct with an array field (`[u8; 16]`) has no `DeriveClone` (R-Reflect: an array has no canonical `Clone`): hold the arrays in a `copy` struct |
| `std::cmp` | `Eq`, `Ord`, `Hash`, `Order` (itself `Eq`, `Ord` and `Hash`; `reverse`, `then`, `then_with`, `is_lt`, `is_le`, `is_gt`, `is_ge`, `is_eq`, `is_ne`), their impls for the built-in types and `Unit`, and `DeriveEq`, `DeriveOrd`, `DeriveHash`; `Ordinal` (`d.ordinal()`, a variant's index) and its derive `DeriveOrdinal`; `min`, `max`, `clamp`, `min_by`, `max_by` over `forget` values, and `minmax`, which hands two values back in order and so takes any; `Reverse<T>`, `T` ordered backwards (a min-heap, a descending sort); `Hasher`'s `write_u8` to `write_u64`, `write_usize`, and `write_bytes`/`write_str`, the length-prefixed byte path `Str`, `&[u8]` and `String` hash through; `KeyView`, a key type's one borrowed form (`type View`, `hash_view` feeding the words `hash` does, `eq_view`), implemented for `String` and `Buf<u8>` as `&[u8]`, by which `std::map` and `std::set` look keys up ; `OrdView`, the same for `std::btree` (`type View`, `cmp_view`), for keys that need not hash|
| `std::codec` | serialization: the traits `Encode` and `Decode` over a data model (scalars, strings, byte strings, options, sequences, tuples, structs, enum variants, maps), the effects `Encoder` and `Decoder` a format implements (`Decoder` reads a string or byte string as `read_str`'s or `read_bytes`'s length, then a string's text by `copy_text`, appended to a `String` with room for it where the reader vouches it is UTF-8 with no second check (JSON's from the view `JsonIndex::build` checked, an escaped string unescaped into it; the binary format's checked there), else `copy_str`, one copy out of the input into a `Buf` with room for it, or `read_into` where the input does not hold the bytes as they are: a JSON escape, a JSON byte string; `peek_kind` answers the `Kind` of the value next in a self-describing format, serde's `deserialize_any`, which the binary format refuses), the binary format (`Binary`, `BinaryReader`), JSON (`Json`, and `JsonReader`, strict RFC 8259 reading an object's keys in any order, over a `JsonIndex` of the text's token offsets that `std::scan` finds 64 bytes at a time before the read; floats in serde_json 1.0.154's layout, `1e+16`, which `put_json_f64` and `put_json_f32` write), impls for the scalars, `String`, `ByteBuf`, `Buf`, `Box`, `Option`, `Result`, tuples and (in `std::map`) `HashMap`, the derives `DeriveEncode`, `DeriveDecode` (for any type whose fields have impls, memory-owning ones included), and `to_bytes`, `from_bytes`, `to_json`, `from_json`, `from_json_in` (reusing one `JsonIndex` from document to document), `from_json_with` (`JsonOptions`: the depth, and whether a key given twice is refused, where by default a struct reads the first), `encoded_len`, `from_bytes_with` (other `Limits`) and `from_cursor` (out of a `std::wire::Cursor` that then stands past the value), `to_bytes_in`, `to_json_in` (appending to a buffer reused from value to value: one pass when its spare capacity holds the encoding; `to_bytes` sizes the encoding in a pass that formats nothing, then writes it in one; `to_json` writes in one pass, the writer growing the buffer from 128 bytes, so it and `to_json_in` take an `Alloc {alloc: tail}`, one whose allocation halts rather than aborts, as the heap's does; both answer a `JsonKeyError` for a map's key that is no string, finite number, `Bool`, `char` or variant without payload); per-field renaming, skipping and defaults (serde's `rename`, `skip`, `default`) through `impl Fields for T` answering a `Field` per declared name, read by `DeriveEncodeFields` and `DeriveDecodeFields`, a skipped or absent field decoding as its zero value from `ZeroReader`; `Ignored`, any one value passed over; `Entries<K, V>`, a map as its entries in order, whose keys may own memory (a JSON object's names), where `HashMap` decodes `copy` keys; a decode costs at most in proportion to its input, whatever it holds: nesting past 128 levels, and more than 1,024 elements that take no bytes, are errors (`Limits` sets others, `Limits::none()` none); a failed decode is a `DecodeError` naming the byte offset, what was expected, the field, and for JSON the line and column; `Debug` for `DecodeError`, `ByteBuf`, `Ignored`, `Field` and `Kind`, as the derive writes a struct |
| `std::command` | other programs: `Command` (`new(name)`, then `.arg(a)`, `.args(&[a, b])`, `.var(name, value)`, `inherit_vars(but)`, `input(bytes)`, `stdin`/`stdout`/`stderr(Stdio::{Inherit, Null, Piped})`, `errors_to_output`, a shell's `2>&1`, `own_group`; `Clone`), which `spawn(&prog, &dir)` starts, `status(&prog, &dir, until)` runs to its end and `output(&prog, &dir, limit, until)` too, keeping `limit` bytes of each output (`Output { status, stdout, stderr, cut }`); `prog` is a `Program`, which is run and not read: `search_path()?.find(b"git")`, `main`'s one `SearchPath` of the directories `PATH` names (`SearchPath::of(&[&dir])` of others), or `Program::open(&dir, path)`. A `Child` answers what comes next of it, `next(&mut b, until)` an `Event::{Stdout, Stderr, Ended}`, and `wait`, `signal(SIGTERM)`, `take_stdin`, `take_stdout`, `take_stderr` (a `ChildPipe`); dropping it kills and reaps the program. `ExitStatus::{Code(n), Signal { signal, core }}`. The effect `Processes`, its handlers `Blocking` (`Sys`) and `Evented(slots())` (`Reactor`), beside one of `Fs`; under `weir test` and `weir explore` a program is a script (`std::device`'s `op_spawn`). Linux 5.11 and later, not under `--confine` |
| `std::compress` | deflate (RFC 1951), alone, in zlib's wrapping (RFC 1950: Git's objects, PNG, HTTP's `deflate`) or in gzip's (RFC 1952), a `Format`: `compress(format, src)` and `decompress(format, src, max)` of whole buffers, `max` the bytes to make at most; `Compressor` (`write_all`, `flush`, `finish`, `reset`; `compress` into a buffer in any region) at a `Level` (`FAST`, `DEFAULT`, `BEST`, or `new(1..=9)`), which gives what it makes to a sink; `Decompressor`, which takes its input from a source (`fill` and `consume`, `read`) or as it comes (`push`, `finish`; how much was taken says where a stream ends), reads a gzip file's members as one, and checks every checksum and length; a `DecompressError` says why not. No zstd, no brotli and no preset dictionary |
| `std::cstr` | text for an `extern "C"` function: `CStr`, borrowed bytes that end in their one NUL (`CStr::new`, `CStr::until_nul` of a buffer C filled, `bytes`, `with_nul`), and `CString`, which owns them (`CString::new(text)`, `from_buf`, `into_buf`, `as_cstr`); each refuses a NUL inside and says where (`NulError`). `c.start()` is the `&u8` to pass where C declares `const char *`; a `Str` is passed as it is |
| `std::csv` | CSV (RFC 4180, and what files do past it): `CsvReader::new(b',')`, whose `next(from)` lends each record of a source closure (`\|b\| file.read_next(b, &mut at)`) as a `CsvRecord` (`get(i)`, `iter()`, `len()`, `place(i)`, a field's line and column) with no copy a field, holding no more than `max_record` bytes of a record, and whose `decode::<T>(from)` answers it as a type with `Decode`, a struct's fields found by the header's names; `CsvRecord::decode`, the fields in order, for a text with no header; `CsvReadOptions` (`quotes`, `bare_quotes`, `trim`, `ragged`, `max_record`), and `with_quote` for another quote than `"`; `CsvError`, which tells a row at fault (`Mistyped`, `Uneven`: the next call goes on) from a text (`Malformed`) and a source (`Unread`); and `CsvWriter::new(b',')`, which appends to a `Buf<u8>` fields (`field`, `end`) and values with their header (`encode`), quoted where they need it, by `CsvWriteOptions` (`crlf`, `header`), a value that could not be read back being a `CsvShapeError` |
| `std::debug` | `Debug`, how a value is shown to a programmer, Rust's `{:?}` (`"a\tb"`, `'\u{301}'`, `Some(3)`, `[1, 2]`, `Point { x: 1, y: 2 }`), with a byte view and a `Buf<u8>` as a byte string literal `b"GET /\r\n"`; its impls for the built-in types, `String`, `Cow`, `Utf8View`, `Buf`, `Box`, `Option`, `Result`, the tuples, the ranges (`1..4`), `Order`, `Reverse`, `std::bytes`' errors and `Utf8Error` (every other std type's is in its own module, which loads `std::debug` only for a program that can show a value: surface.md §11); `DeriveDebug`; `debugged(&x)`, a `Display` view of `x`'s `Debug` text, what an `f"…"` hole `{x:?}` writes; `push_debug` and `debug_string` into a `String` in any region; `debug_str(b)` (`DebugStr`, compared by its bytes) and `put_debug_str`, bytes shown as text, Rust's `{:?}` of a `str`, each byte outside a well-formed sequence `\xHH` as Rust shows an `OsStr` or `Path` (`"a\xFFb"`) |
| `std::default` | `Default`, a type's zero or empty value (`default()` with `Alloc` in its row, as `clone`'s), for the scalars, `Bool`, `char`, `Str`, `Unit`, `Option`, `Box`, `Buf` and the tuples, and `DeriveDefault` for structs; `Option::unwrap_or_default`, `Result::unwrap_or_default`; `take(&mut x)`, which moves a value out and leaves the default (Rust's `mem::take`). `String`, `Deque`, `HashMap`, `HashSet`, `BinaryHeap`, `BTreeMap` and `BTreeSet` implement it (empty) in their own modules |
| `std::deque` | `Deque<T>`, a double-ended queue in any region (Rust's `VecDeque`), a ring whose capacity is a power of two; of linear elements too, by `try_push_back`, `try_push_front` and `drain`: `push_back`, `push_front`, `pop_front`, `pop_back`, `front`, `back`, `get` and their `_mut`, `insert`, `remove`, `swap`, `rotate_left`, `rotate_right`, `append`, `split_off`, `remove_range` (each that takes an index or a range beside its `_checked` form); the elements as slices, `as_slices` and `as_mut_slices` (two runs, for a `writev`) and `make_contiguous` (one: `d.make_contiguous().sort()`); `contains`, `binary_search`, `retain`, `extend`, `from_iter`, `truncate`, `clear`, `reserve`, `capacity`, `shrink_to_fit`; `for x in &d` and `for x in &mut d`, `iter` and `range(lo, hi)` (double-ended), `iter_mut`, `into_iter` (the elements by value, double-ended); `==`, `clone`, `Default` (empty) |
| `std::device` | the device operations and their runners (§10): `sys_run`, `sys_try`, `sys_run_in`, the `op_…` operations each an operand of one of those, the simulated disk's controls, and `Fd`; a driver's module, where `std::fs`, `std::net` and `std::time` are the programs' |
| `std::durable` | durable functions: `Durable<E>` answers each op of `E` from a `Journal` when it holds the answer and journals it otherwise, unless the answer holds a `Retry<E>` (a failure that may pass): that one settles no step, only the same op with the same arguments may follow it, and the step's record holds it ahead of the settled answer, so a replay answers the refusals in order, then the settled answer. `open_journal(dir, workflow)` checks the file's header (format, version, workflow) and records (CRC-32C, step) and returns a linear `Log` for `JournalFile(&log)`, or `Error<JournalError>` (`NotAJournal`, `Version`, `Foreign`, `Corrupt`; a torn last record is no error). `Journal.key()` gives the service a `Key` pairing the application's unique `Workflow` with the zero-based step (docs/systems.md §24) |
| `std::effect` | what an effect-generic handler's clause names (§6.8): `Op { effect: Str, name: Str, index: usize }`, the operation it handles, and the effect `Forward<A, R>` (default `portable migrates cross`, `once forward(args: A) -> R`) its instances answer; elaboration names both by path, so a program's own `Op` or `Forward` is another item |
| `std::env` | the program's name, arguments and environment variables as bytes, over `Env`, each `Buf<u8>` in the caller's chosen region: `arg(i)`, `args()` (all of them, one read each), `args_len()`, `arg_string(i)` (the checked text: an `Err` for bytes that are not UTF-8, never a panic), `var(name)`, `var_or(name, default)`, `vars()` (every variable as its name and value, bytes where Rust's `env::vars` panics on one that is not UTF-8) and `program()` (`argv[0]`, `None` without one); `GivenEnv(program, args, vars)`, the `Env` a test gives the code it runs |
| `std::error` | the errors of I/O, in a module that loads no reader or writer: `ErrorKind`, the `copy` error every I/O function of std answers (`Err(NotFound)`; `Uncategorized(n)` an errno it names no kind for, Rust's name; five kinds with no errno, Rust's `UnexpectedEof` and `WriteZero`, which std's own loops answer, `InvalidData`, a file read as text that is not UTF-8, and `Other`, a program's own, and `TooLong`, an input past the limit its reader was given; `errno()`, an `Option<Int>`; `Display` as glibc's `strerror`) and `kinded`, which makes an errno one; `Error<M>`, Rust's `io::Error`: a kind (`from Kind`, so `?` makes one of an `Err(kind)`) or a kind with a value `M` saying more (`Custom`: a `Str`, which keeps it `copy`, a `String` in any region, an error type of the program's own), with `new`, `other`, `from_raw_os_error`, `kind`, `raw_os_error`, `get_ref`, `get_mut`, `into_inner`, and Rust's `Display` (`No such file or directory (os error 2)`) and `Debug` (`Os { code: 2, kind: NotFound, message: "…" }`, `Kind(UnexpectedEof)`, `Custom { kind: Other, error: "…" }`); `context(what, r)`, which puts what was being done before `r`'s error as a `Context<C, E>`, a chain with no allocation whose `cause` is there to match (`a.toml: No such file or directory`) |
| `std::filelock` | advisory locks on files, between tasks and between programs: `lock(dir, path, Exclusive, until)`, which waits to an `Option<Instant>` (`TimedOut`), `try_lock(dir, path, Shared)`, an `Option`, and the `FileLock` each answers, which owns the file, open (`file`, `file_mut`, `close`), and gives the lock back when it is dropped, a cancelled task's too |
| `std::fs` | files beneath directories, as typed handles: `Dir` (`cwd()`, `named(path)` for a path the command line names, `preopen`; `into_fd` hands its descriptor on unclosed; opens by method, `open`, `create`, `create_new`, `open_or_create`, `create_with(path, Create { permissions, existing })`, whose `Existing` is `Empty`, `Keep` or `Refuse`, `append` and `append_with` (its permissions given; an `Appender`, each of whose writes finds the file's end and writes there in one step), `open_rw`, `truncate`, `open_dir`, `open_dir_nofollow`; `mkdir`, `mkdir_with(path, permissions)`, `create_dir_all` (Rust's: an existing directory is fine, an existing file fails), `remove`, `rename`, `rename_new` (a taken name is `AlreadyExists`, in one step), `exchange` (two names swapped), `hard_link`, `names`, `read_dir` (each `DirEntry`'s name and `FileType`, from the listing), `list` (the same entries into a `Listing` the caller keeps, its buffer reused from one directory to the next: `len`, `get` a name and kind, `split_off`) and `read_all` (into the region the caller names; `read_all_within(path, max)` refuses a longer file, `TooLong`), `read_to_string` (`InvalidData` when it is not UTF-8), `copy(from, &to_dir, to)`, `remove_dir_all` (links removed, never followed, at any depth), `metadata`, `symlink_metadata`, `dir_metadata`, `try_exists` (no `exists() -> Bool`), `symlink`, `read_link`, `sync`, `sync_tree` (all that is beneath it), `unsynced` (the directory whose files' closes wait for no disk, for many files made at once; every other close is a sync), `write_all`, `write_atomic` (a temporary file beside the target, written, synced and renamed over it, then the directory synced; a directory refused first, a link kept a link, the replaced file's permissions kept less the umask)) and `Reader` (`read_at`, `read_exact_at`, `read_next(b, &mut at)`, the file as a source for `std::io`'s readers, `size`, `read_to_end`, `read_to_end_within`, `metadata`), each closing itself when dropped; `Walk` (`Walk::new(path)`, `next(&dir)` a `WalkEntry` of `path`, `kind` and `depth`, `skip_dir`, `path`: a tree in the order of its names, no link followed, a few descriptors kept); `LineBlocks` (`new`, `with_block`, `limit_line`, `restart`, `next`: a file as blocks of whole lines in one reused buffer, `BLOCK_BYTES` (128 KiB) a read, for a search that looks for a line's bounds only around a match); and `Writer` (`write_all` at its cursor, `write_at`, `write_all_at`, `read_at`, `read_exact_at`, `size`, `set_len`, `set_len_allocated` (its room on the disk taken first), `metadata`, `sync`, `buffered`), `linear`, whose `close` answers whether the data reached the device and which an abort or a `?` abandons; `BufferedWriter` (`w.buffered()`: `write_all`, `write_fmt`, `flush`, `sync`, `close`), `linear` too, which writes `WRITE_BUFFER` (8 KiB) at a time, formats a `Display` value (`write_fmt(f"…")`) straight into its buffer, leaves itself as it was on a failed write, and whose abort drops what it held; `Metadata` (`file_type`, `is_dir`, `is_file`, `is_symlink`, `len`, `permissions`, `modified`, `accessed`, `changed`, `created` (`Unsupported` where the file system keeps no birth time), Unix's `dev`, `ino`, `mode`, `nlink`, `uid`, `gid`, `rdev`, `blksize`, `blocks`, `same_file(other)`), `FileType` (`File`, `Directory`, `Symlink`, `Fifo`, `CharDevice`, `BlockDevice`, `Socket`), `Permissions` (`readonly`, `mode`, `from_mode`); each method answers an `error::ErrorKind`; the effect `Fs` whose ops (`open_errno`, …) a handler implements over raw `Fd`s, and its executors `Blocking` and `Evented` |
| `std::fun` | the closure traits `Fn0` to `Fn3` behind `F: Fn(…) -> R`, each with an associated row `row E;` |
| `std::glob` | Unix shell patterns as the `glob` crate 0.3.4 has them, over bytes: `Pattern` in any region (`new`, a `PatternError` with the crate's position and text; `matches`, `matches_with` and `MatchOptions`, `matches_path`, `escape`, `as_bytes`; `Display`, `Eq`, `Clone`), a byte that is not UTF-8 one character of its own; `glob_in(dir, pattern)` and `glob_in_with`, a walk beneath a `Dir` (`next`, or `next_file` for files alone) in the crate's order with each listed name's kind from the listing (`**` does not descend through a link, so a link to an ancestor loops no walk), `Paths::next` answering a `PathBuf` or a `GlobError` (a directory that could not be read, a name written out that could not be looked at, or `LeavesDirectory` for an absolute pattern, a `..` past the `Dir` or such a name that links out of it); at most `STARS` (64) `*` and `**` a pattern |
| `std::graph` | directed graphs over dense ids (`std::id`): `Edges::from_pairs(n, &pairs)`, the edges of each node beside each other in one buffer (`of(n)`, `nodes`, `len`, `reversed`), and a `panic` there alone where an edge leads from or to no node; `components()`, the strongly connected ones, numbered so that what a node leads to comes before it (`of(n)`, `members(g)`, `on_cycle(n)`, `len`); `order()`, each node after what it leads to, or the nodes of a cycle; `reached(&from)`, a `BitSet`; all in O(nodes + edges) with no recursion |
| `std::grapheme` | what a reader takes for one character: `graphemes(b)`, the extended grapheme clusters of a text (UAX #29, at `std::ucd`'s Unicode version), views of it; `std::width::str_width` of one is its columns |
| `std::hash` | checksums and digests over byte views, with no allocation and no `Panic`: `crc32` (IEEE) and `crc32c` (Castagnoli), and `adler32` (zlib's, from 1), `fn(crc: u32, b: &[u8]) -> u32` folded over a stream in pieces (slicing-by-16); `Sha256`, `Sha512` and `Sha1` (`new`, `update`, `finish`, a `copy` state; SHA-1 for the protocols that name it only) and the one-shot `sha256`, `sha512`, `sha1`; the trait they implement, `Digest`, for code over any and for a digest of your own; `Hmac<D>` (`new(key)`, `update`, `finish`, and `verify(tag)` in constant time) and the one-shot `hmac::<Sha256>(key, msg)`; `eq_ct`, constant-time equality of two views. No cipher, signature or password hashing: the module's page says why |
| `std::heap` | `BinaryHeap<T>`, a max-heap by `Ord` in any region (a min-heap over `Reverse<T>`): `push`, `try_push` (within the buffer's room, no `Alloc`), `pop`, `peek`, `from_buf` (heapified in O(n)), `from_iter` (collected, then heapified), `into_buf`, `into_sorted_buf`, `append`, `retain`, `drain`, `iter`, `clone`, `reserve`, `shrink_to_fit`, and in place of Rust's `peek_mut` guard `replace_top(x)` and `update_top(\|t\| …)`, each one sift; `Default` (empty); `Debug` as `[a, b]` |
| `std::hex` | hexadecimal (RFC 4648 §8): `Case` (`Lower`, `Upper`) with `encode` (appending to a `Buf<u8>` in any region), `encode_slice` (into a caller's buffer) and `digit`; `decode` and `decode_slice`, either case, or a `DecodeError` (`InvalidByte(i)`, `OddLength(n)`, `BufferTooShort(n)`); `encoded_len`, `decoded_len`, `value` (a digit's); `Debug` for `Case` and `DecodeError` |
| `std::id` | dense ids and the tables they name, in any region: `Id` (`of(n)`, `index()`), a small number as a type of the program's own, derived for a struct over an integer (`impl Id for RowId = DeriveId;`) or a fieldless enum (`DeriveVariantId`; `usize`, `u32`, `u16`, `u8` are ids too); `Table<I, T>` (`push` answering the row's id, `at` and `at_mut`, `get` and `get_mut` for an id that may be of no row, `get_pair_mut` for two at once, `next_id`, `ids`, `iter`, `iter_mut`, `pop`, `truncate`, `with_capacity`, `reserve`); `Slab<I, T>`, rows that are also taken out one at a time, their places given again (`insert` answering the id, `remove`, `at`, `at_mut`, `get`, `get_mut`, `len`, `iter`, `retain`); `IdMap<I, V>`, a value for some ids at an array's price (`insert`, `get`, `get_mut`, `remove`, `contains_key`, `len`, `iter`, `retain`, `clear`); `BitSet<I>` (`insert`, `remove`, `contains`, `insert_range(a..=b)` and `remove_range` a word at a time, `union_with` answering whether it grew, `intersect_with`, `difference_with`, `is_subset`, `is_disjoint`, `iter`); `Interner<I, T>`, each distinct value one id (`id`, `id_of`, by a `KeyView` `id_view` and `id_of_view`, `at`); `ListInterner<I, T>`, the same for lists, in one buffer |
| `std::io` | the effect `Write`, Rust's `io::Write` (`write`, a prefix's count or an `ErrorKind`; `flush`), with `write_all` (`Interrupted` retried, `WriteZero`) and `write_fmt` (a `Display` value's text, no allocation) and the handlers `BufWrite` (into a `Buf<u8>` in any region), `SharedBufWrite` (into one behind a `Mutex`, for code that suspends), `StdoutWrite` and `StderrWrite` (each write pushed through the root's `try_write`, failing with the stream's error, `BrokenPipe` or `StorageFull`, a failure of an earlier `print` included; a captured stream never fails), `SliceWrite(&mut b, &mut at)`, `NullWrite`, the layers `CountWrite(&mut n)` and `LimitWrite(max)`, and `FailingWrite(kind)`; `read_line`, `read_line_within(&mut b, max)` and `read_to_end` over `Stdin`; and for any **source** of bytes, a closure that fills a view and answers a count, 0 at the end (`\|b\| socket.recv(b, until)`, `\|b\| file.read_next(b, &mut at)`, `\|b\| read_slice(data, &mut at, b)`), and any **sink**, its mirror: `read_exact`, `read_record` (an end before the first byte is `Ok(false)`, inside one `UnexpectedEof`), `read_rest(&mut out, max, from)`, `copy(max, from, to, &mut scratch)`; `ReadBuffer`, 4 KiB between a source and its reader (`next_line`, a view; `read_line`, `read_until`, `skip_until`, `read_exact`, `read_record`, `peek`, `fill`, `buffer`, `consume`, `read`), and `WriteBuffer`, its mirror (`write_all`, `write_fmt`, `flush`, `finish`, `abandon`), `linear`. A limit passed is `Err(TooLong)`, never a cut |
| `std::ip` | internet addresses, pure values with their text: `Ipv4Addr`, `Ipv6Addr`, `IpAddr` (`V4`, `V6`) and `SocketAddr`, an address and a port in one struct (`a.ip`, `a.port`, `scope_id()`), with constructors `v4(a, b, c, d, port)`, `loopback(port)` and `any(port)`. `parse` takes the texts Rust's `FromStr` takes, as an `Option`; `Display` writes RFC 5952's. `is_loopback`, `is_private`, `is_link_local`, `is_multicast`, `is_unspecified`: `IpAddr`'s read `::ffff:127.0.0.1` as `127.0.0.1`, which Rust's do not |
| `std::iter` | the trait `Iterator`, its adapters (`map`, `copied`, `cloned`, `filter`, `filter_map`, `flat_map`, `flatten`, `peekable`, `scan`, `inspect`, `map_while`, `fuse`, `enumerate`, `zip`, `take`, `skip`, `chain`, `take_while`, `skip_while`, `step_by`) and consumers, which borrow it (`fold`, `try_fold`, `reduce`, `sum` and `product`, which halt with "integer overflow" as `+` and `*` do and so have `Panic` in their row, `wrapping_sum` and `wrapping_product`, their `+%` and `*%` forms for a checksum, `count`, `any`, `all`, `min`, `max`, `min_by`, `max_by`, `min_by_key`, `max_by_key`, `find`, `find_map`, `position`, `last`, `nth`, `for_each`, `collect` into a `Buf` in any region, `partition`, `eq`, `eq_by` (by a function of the two items, which may be of two types), `cmp`, `is_sorted`, `is_sorted_by`, `is_sorted_by_key`); `DoubleEndedIterator` (`next_back`, `rev`, `rfind`, `nth_back`, `rfold`) and `ExactSizeIterator` (`len`), with the functions over `it: &mut I` that `it.m(…)` calls on an `Iterator` declaring no method `m`: `rposition`, `unzip`, `collect_exact` (`collect` of an `ExactSizeIterator`, its storage taken once), and `try_collect` (a `Result<Buf<T>, E>` from items of `Result<T, E>`, stopping at the first `Err` and destroying what it collected); the sources `from_fn(f)`, what `f` answers until its `None`, and `successors(first, f)`, a value and what `f` makes of each until a `None`; `FromIterator` (`Buf`, `Deque`, `String` from `char`s; `HashMap`, `HashSet`, `BTreeMap`, `BTreeSet` and `BinaryHeap` have an inherent `from_iter` of the same spelling, an impl whose element needs `Hash`, `Eq` or `Ord` being R-Canon); and the ranges `Range` (`a..b`) and `RangeInclusive` (`a..=b`), `copy` values each `iter()` walks; `v.iter()` on a `Buf`, a `Deque`, a slice or an array yields `&T` items, which `copied()` turns into copies, from either end, as `HashMap`'s `iter`, `keys`, `values` and `HashSet`'s `iter` yield borrows |
| `std::json` | JSON as a value, serde_json 1.0.154's `Value` (no `preserve_order`): `Json` (`Null`, `Bool`, `Number`, `String`, `Array`, `Object`) with `is_*`, `as_*`, `get` and `get_mut` by key, `at` and `at_mut` by position, `pointer` and `pointer_mut` (RFC 6901), `take`, `clone`, `==`, `Default` (`Null`), `Debug` and `Display` (compact) as serde_json writes them, and `pretty()` (`{:#}`); `Number` (an integer that fits `u64`, a negative one that fits `i64`, or a finite `f64`); `Map`, a `BTreeMap<String, Json>` looked up by a key's bytes, with its `get_or_insert` and `get_or_insert_with`; `from_slice` and `Reader` (one pass over a borrowed view, 128 levels deep, a float the nearest to its text, the first fault in input order in serde_json's words at its line and column); `to_string` and `to_string_pretty` of any `Encode` value; `to_value` and `from_value` between a `Json` and any `Encode` or `Decode` type, with serde's error texts; `SyntaxError` (`line`, `column`, `is_eof`), what reading a text or writing a value answers, which owns nothing, so `expect` and `ok` take its results; `Error`, that or the message of a value of another type (`from_value`), which a `?` makes of either; serde's error vocabulary `Unexpected`, `Expected` and `DataError`, for any format that words its data errors as serde does. Every allocating call serves the region of the value it builds |
| `std::lend` | lending cursors, whose items borrow the cursor until the next pull: the trait `LendMut<T>` (`&mut T` items: `v.iter_mut()`), with the adapters `filter`, `take`, `enumerate`, `map` (an `Iterator` of the values it makes) and `for_each`, and `LendSliceMut<T>` (`&mut [T]` items: `v.chunks_mut(n)`), with the same but `filter` |
| `std::lockfree` | `LockFreeMap<K, V>`, a fixed-size concurrent hash map |
| `std::log` | logging as an effect: `Level` (`Error` < `Warn` < `Info` < `Debug` < `Trace`; `parse`, `as_str`), the effect `Log` (`enabled(level, target)`, `record(level, target, message, fields)`), `log(level, target, &x)` and `error`, `warn`, `info`, `debug`, `trace` over a `Display` value, formatted into a 1 KiB stack buffer only when enabled (a longer message cut and ended with `…`); `log_with(level, target, &x, fields)` and `error_with` to `trace_with(&x, fields)`, whose `fields: &[Field]` are names with typed, unformatted values, made by `field(name, x)` (a number, a `Bool`, a `Str`, a type with `ToValue`) and `text(name, bytes)`: a `Value` is `Signed`, `Unsigned`, `Float`, `Flag` or `Text`; handlers `ToStderr(max)`, `Capture(&mut out, max)` (no task logs to it), `Discard`, `Filter(max, prefix)` |
| `std::map` | `HashMap<K, V>` in any region: `insert` (the stored key stays), `try_insert` (a new key only, else the pair back), `insert_within_capacity` (no `Alloc`; the pair back where there is no room), `get`, `get_mut`, `get_pair_mut` (two values at once), `get_key_value`, `contains_key`, `remove`, `remove_entry`, `remove_if` (changes a value and may remove its entry, one probe), `shift_remove` (keeps the order, O(n)), `retain`, `drain_if` (the entries a test accepts, by value), `extend`, `from_iter` (from `(K, V)` pairs), `clear`, `capacity` (no insertion allocates while `len()` is below it), `reserve`, `shrink_to_fit`; Rust's `entry` as `get_or_insert(k, v)`, `get_or_insert_with(k, \|\| v)` and `get_or_insert_from(&k, \|k\| (key, v))` (hashbrown's `entry_ref`: the owned key made only on a miss), each one hash and one probe answering `&mut V`; lookups by a key's `std::cmp::KeyView` (Rust's `K: Borrow<Q>`, one view a key type: `&[u8]` for `String` and `Buf<u8>`), one hash and no key made: `get_view`, `get_mut_view`, `get_key_value_view`, `contains_view`, `remove_view`, `remove_entry_view`, `get_or_insert_view(q, \|q\| (key, v))`; `iter` (`(&K, &V)`), `keys`, `values` (borrows, for every `K` and `V`, from both ends), `iter_mut` (`for (k, v) in &mut m`) and `values_mut` (lending cursors), `drain` and `into_iter` (`(K, V)` by value); `clone`, `==` (order-insensitive); `Default` (empty); `Debug` as `{k: v, …}` in iteration order |
| `std::math` | the methods and constants of `f32` and `f64` (§2.1), ported from musl's fdlibm-lineage C into Weir so every target gives the same bits: `PI`, `TAU`, `E`, `LN_2`, `LN_10`, `LOG2_E`, `LOG10_E`, `SQRT_2`, `FRAC_PI_2`, `FRAC_PI_4`, `FRAC_1_PI`, `FRAC_1_SQRT_2`, `INFINITY`, `NEG_INFINITY`, `NAN`, `EPSILON`, `MAX`, `MIN`, `MIN_POSITIVE`; `sin`, `cos`, `sin_cos`, `tan`, `asin`, `acos`, `atan`, `atan2`, `sinh`, `cosh`, `tanh`, `asinh`, `acosh`, `atanh`, `exp`, `exp2`, `exp_m1`, `ln`, `log2`, `log10`, `ln_1p`, `powf`, `powi`, `hypot`, `cbrt`, `fract`, `round_ties_even`, `next_up`, `next_down`, `signum`, `is_sign_negative`, `copysign`, `clamp`, `is_finite`, `is_infinite`, `to_degrees`, `to_radians`, `div_euclid`, `rem_euclid`; `total_cmp`, IEEE 754's total order as an `Order`, which sorts floats: `v.sort_by` with `a.total_cmp(b).is_lt()` |
| `std::memfs` | `MemFs`, an in-memory file system for tests, the effect `MemTree` it serves, and `root`, its root `Dir` |
| `std::net` | sockets as typed handles, each owning its descriptor and closing it when dropped (a task it is moved into closes it however the task ends, or never starts): `Listener` (`Listener::bind(addr, backlog)`, port 0: the system picks one; `bind_shared`, a port several listeners take; `accept(until) -> Result<Socket, ErrorKind>`, `local_addr`, `shutdown` stops it, `close`) and `Socket` (`Socket::connect(addr, until)`, `Socket::connect_host(name, port, until)`, `recv(&mut b, until)`, `send(b, until)`, `send_all` and `recv_exact`, which loop over short counts (`WriteZero`, `UnexpectedEof`), `set_nodelay`, `set_keepalive`, `set_recv_buffer`, `set_send_buffer`, `shutdown(Shutdown::Write)` (`Read`, `Write`, `Both`; the half-close), `local_addr`, `peer_addr`, `close`), each answering an `error::ErrorKind`, `close` the close's own, which a drop drops; `from_fd`, `fd()` and `into_fd` (the descriptor handed on unclosed, as Rust's `into_raw_fd`) on both for an executor's author; `UdpSocket` (`bind`, `send_to`, `recv_from`, `set_broadcast`) and its `Datagram`; `resolve(name, port, &mut addrs, until)`; the effect `Net` whose ops (`recv_errno`, …) a handler implements, and the executors `Evented` and `Blocking` |
| `std::num` | the methods of the integer types and `Int` beyond §10's built-ins (§2.1), Rust's names and panics: `pow`, `checked_pow`, `saturating_pow`, `wrapping_pow`, `div_euclid`, `rem_euclid`, `checked_div_euclid`, `checked_rem_euclid`, `is_multiple_of`, `div_ceil`, `next_multiple_of`, `checked_next_multiple_of` (unsigned), for a power of two and with no division `align_up`, `checked_align_up`, `align_down` (unsigned), `abs`, `checked_abs`, `unsigned_abs`, `abs_diff`, `signum`, `checked_neg`, `min`, `max`, `clamp`, `is_power_of_two`, `next_power_of_two`, `checked_next_power_of_two`, `isqrt`, `checked_isqrt`, `ilog2`, `ilog10`, `checked_ilog2`, `checked_ilog10`, `bit_width` (unsigned), `leading_ones`, `trailing_ones`, `reverse_bits`, `unbounded_shl`, `unbounded_shr` (a shift by any amount), `overflowing_add`, `carrying_add`, `overflowing_sub`, `borrowing_sub` (unsigned: a word and its carry, for longer sums), `to_le_bytes`, `to_be_bytes` (`u16` to `u64`), `midpoint`; and `u8`'s ASCII methods, as `char`'s: `is_ascii`, `is_ascii_digit`, `is_ascii_hexdigit`, `is_ascii_uppercase`, `is_ascii_lowercase`, `is_ascii_alphabetic`, `is_ascii_alphanumeric`, `is_ascii_whitespace`, `is_ascii_punctuation`, `is_ascii_graphic`, `is_ascii_control`, `to_ascii_lowercase`, `to_ascii_uppercase`, `eq_ignore_ascii_case` |
| `std::option` | the methods of `Option` (Rust's set, among them `map`, `and_then`, `filter`, `ok_or`, `unwrap_or`, `unwrap_or_else`, `map_or`, `map_or_else`, `or`, `xor`, `zip`, `flatten`, `transpose`, `inspect`, `is_none_or`, `insert`, `get_or_insert`, `get_or_insert_with`, `take`, `take_if`, `replace`, `copied`, `cloned`, `unwrap_or_default`), each `pub const fn` (§5.10) but those that run another module's trait impls (`cloned`, `unwrap_or_default`) |
| `std::panic` | `catch_panic`, which turns a panic into an `Err`; `catch_detail(&mut into, f)`, the same with what was said beside the message, the two sides of an `assert_eq`; `panic_with(m, detail)`, which says it; `details` with `detail_since`, and `last_detail`, for a handler of `Panic` of your own |
| `std::parallel` | loops whose items run on several threads, as rayon's (`for_each` over the numbers below `n`, `for_each_mut` over the elements of a slice, `for_each_chunk_mut` over its chunks, `map` into a `Buf` of any `Alloc` that threads may share, so not an arena's, `fold` whose parts are joined in order, `find` the lowest), through the effect `Parallel` (`width`, `run`; default `portable migrates cross`): `Threaded(atomic(8))` runs a loop and those inside it on 8 threads at most, the 7 it starts being for all the loops under it, whichever threads begin them; `Sequential` runs them on the calling thread. What comes out is the same whatever the threads, a sum of floats bit for bit; the first panicking item's panic goes on in the caller; an item allocates nothing of the loop's, cannot wait, and lets nothing but that panic out |
| `std::path` | Rust's `std::path` on Unix over bytes: `Path`, a `copy` view (`new`, `components`, `parent`, `ancestors`, `file_name`, `file_stem`, `extension`, `is_absolute`, `has_root`, `starts_with`, `ends_with`, `strip_prefix`, `join`, `with_file_name`, `with_extension`, `with_added_extension`, `relative_to`, `normalize_lexically`, `clean` and `clean_into`, which keep the `..` a path starts with, `to_path_buf`), `PathBuf` in any region (`push`, an absolute argument replacing; `pop`, `set_file_name`, `set_extension`, `add_extension`, `as_path`, `from_buf`, `into_buf`), `Components` (an `Iterator` of `Component`: `RootDir`, `CurDir`, `ParentDir`, `Normal`, and `next_back`, `as_path`); `==`, `Ord` and `Hash` by components; `Display` lossy and `Debug` as Rust's (`"a\xFFb"`); all lexical, `std::fs` resolving beneath a `Dir` |
| `std::percent` | percent-encoding (RFC 3986 §2.1): `AsciiSet`, the bytes kept (`add`, `remove`, `add_all`, `remove_all`, `add_range`, `contains`; `Debug` as `AsciiSet { kept: b"…", plus: false }`), with `encode` (appending to a `Buf<u8>` in any region) and `encoded_len`; the presets `NOTHING`, `UNRESERVED`, `PATH_SEGMENT`, `QUERY_COMPONENT`, `FORM` (`application/x-www-form-urlencoded`, a space as `+`, which its `decode` reads back); a set's `decode`, strict (a `DecodeError`, `InvalidEscape(i)`, names a `%` without two digits), `encode_slice`, `decode_slice` and `decode_in_place`, which need no `Alloc`, and `Decoder`, for a text that comes in pieces |
| `std::prelude` | what every module names with no `use` (§9, §10): the built-in types, the prelude's effects and handlers, the prelude's built-in functions and the methods of `Atomic`, `Mutex`, the region owners and byte views, each documented; it holds no code |
| `std::process` | `ExitCode`'s consts `SUCCESS` and `FAILURE` and `from(u8)` (`ExitCode` is the prelude's struct a `main` returns; any other status is `ExitCode { code: n }`) |
| `std::prop` | property tests: `check(\|\| …)` runs a closure on 140 cases, the simplest first and then larger ones at random, and shows the simplest that fails; in it `any()` draws a value of any type that is `Arbitrary` (`impl Arbitrary for T = DeriveArbitrary;`), `any_in(1..=12)` one of a range, `any_of(&xs)` one of a slice, and `while more() { … }` goes round any number of times; `kept("1.0.2", \|\| …)` runs a failure's case again, `check_n(n, \|\| …)` tries `n` cases, `find(n, \|\| …)` answers a `Failure` or `None`, `check_bytes(data, \|\| …)` runs the case a fuzzer's bytes say; an assertion in a task or a `MemFs` stands in `in_case(\|\| …)`. The effect `Case`, whose operations the draws are, serves `Draw` and `Random`; `Explored(atomic(n))` makes each draw a choice of `weir explore` |
| `std::rand` | the effects `Random` and `Draw`, `OsRandom`, and over any `Random`: `next_u64`, `below(n)` (no modulo bias), `range` and `range_inclusive` of any integer type (`Uniform`), `next_f64`, `chance`, `coin`, `fill`, `shuffle` (a `Buf`), `shuffle_slice`, `choose` (an element's borrow), `index`; `Xoshiro` (xoshiro256++ seeded by `splitmix64`, `seed`, `from_state`, `state`, `jump`) with `range` and `range_inclusive` of its own, and its handlers `XoshiroRandom` and `LentXoshiro(&mut g)`, seeded and not cryptographic; `Calm`, the `Draw` handler giving every draw its common answer. A `Random.next()` holds 63 uniform bits under `OsRandom` and `XoshiroRandom` but 31 under `std::sim::SimRandom`, so code building a wider value draws through `next_u64` (three draws) rather than assume the top bits |
| `std::program` | `ran(args, input, main)`: a whole program run inside a test with those arguments and that standard input, a `Ran` with what it wrote (`out`, `err`) and its status (`code`), given to `exit` or returned; `SimStdin(input, atomic(0))`, a scripted standard input for code that is no whole program |
| `std::raw` | the raw-memory built-ins `unsafe` code is written with (§10): pointers, raw allocation, blocks and layouts, and `Ptr`, `Mem`, `Layout` |
| `std::regex` | the `regex` crate 1.13's `regex::bytes::Regex` (its syntax, Unicode classes, case folding, error messages and leftmost-first matching; linear time): `Regex::new(pattern)` in any region compiles a program nothing writes again, shared by `&` across tasks and threads; its `Error` is a `copy` value of `kind()`, `line()` and `column()`, whose `Display` is one line and whose `show(pattern)` is the crate's message, the pattern quoted; `Regex::with_config(pattern, Config { size, captures })` bounds the program and a cache's groups, and with `NoGroups` compiles none, for a pattern from a stranger; `re.cache()` makes a `Cache` (the lazy DFAs' states, the Pike VM's threads) in the caller's region, and each search takes one, `&mut`, and allocates nothing: `is_match`, `is_match_at`, `find`, `find_at`, `shortest_match`, `captures_read` into `CaptureLocations` (`capture_locations`, `get`, `get_match`), `captures` (allocating), as `re.find(&mut cache, hay)`; another regex's cache finds nothing; `capture_name`, `capture_index`, `captures_len`, `may_contain(b)` (whether a match may hold byte `b`); `replace`, `replace_all`, `replacen` and `expand` (`$1`, `${name}`, `$$`) appending to a `Buf<u8>`; `Matches` and `Split`, cursors pulled with the regex, the cache and the haystack (`it.next(&re, &mut cache, hay)`, Rust's `find_iter`, `captures_iter`, `split`, `splitn`; `it.count(&re, &mut cache, hay)`, Rust's `find_iter(..).count()`, which finds only where each match ends); `escape`, `is_meta_character`; `Error` with `kind()` (`Syntax`, `CompiledTooBig`) and the crate's message. A lazy DFA finds a match's end, a reverse one its start, a Pike VM its groups |
| `std::result` | the methods of `Result` (Rust's set, among them `map`, `map_err`, `and_then`, `ok`, `err`, `unwrap_or`, `unwrap_or_else`, `or`, `map_or`, `map_or_else`, `unwrap_err`, `expect_err`, `as_mut`, `inspect`, `inspect_err`, `copied`, `cloned`, `transpose`, `unwrap_or_default`), `unwrap`, `expect`, `unwrap_err` and `expect_err` showing what they drop by `Debug` in the halt, so they `may diverge` (limited code writes `r.ok().unwrap()`, §6.7); `catch`, which turns a `Throw<E>` into a `Result` |
| `std::retire` | deferred destruction, for code within `realtime`: `Reclaimer<T>`, values of one type in one region waiting in slots allocated at `Reclaimer::new(n)`; `retire(v)` moves one in with no allocation, destructor or capability (`Some(v)` back when full), `retire_or_abort` halts instead, the methods `retire_last` and `retire_all` take a `Buf`'s elements, and `rc.reclaim()` runs the destructors where it is called, with that caller's `Free` (idioms.md §15) |
| `std::scan` | vector scanning kernels over byte views, 64 bytes at a time: `Block` (`load`, `load_tail`; `eq`, `lt`, `le`, `non_ascii`, `classify`, `has`, `in_set`, each a `u64` mask of the block's bytes), `blocks` (the cursor over a view's blocks, tail included), `ByteClass` (simdjson's two-table classifier; `ByteClass::of` a set of bytes), `Escapes` and `Quotes` (which bytes backslashes escape and which lie inside strings, carried from block to block), `prefix_xor`, `bits` (a mask's set positions, which a `Buf<u32>`'s `extend_bits` appends as offsets), the searches `find`, `find2`, `find3`, `find_lt`, `find_class` (the first byte in a `ByteClass`), `skip_while` (the first outside it), `count`, `find_all` (the cursor over a byte's offsets, which keeps each block's mask from pull to pull: `std::bytes::lines`), and `digits8` (eight ASCII digits by SWAR) |
| `std::sched` | the built-ins an executor is written with (§10): `Slots` tables (`slot_new`, `slot_park`, `slot_next`, `slot_submit`, …), tasks (`task`, `task_in`), queues of continuations (`queue`, `push`, `pop`) and `migrate`; `std::task`'s `Pool` is the worked example |
| `std::set` | `HashSet<K>`, a hash set over `HashMap`'s table, in any region: `insert` (an equal key held stays), `insert_within_capacity`, `contains`, `get`, `key_at` (by its place in `iter`'s order), `remove`, `shift_remove`, `take`, and by a key's `KeyView` `contains_view`, `get_view`, `remove_view`, `take_view`; `retain`, `extend`, `from_iter`, `iter` (`&K`), `drain`, `into_iter`; the lazy `union`, `intersection`, `difference`, `symmetric_difference` over borrowed keys; `is_subset`, `is_superset`, `is_disjoint`, `clone`, `==`; `Default` (empty); `Debug` as `{a, b}` in iteration order |
| `std::sim` | deterministic simulation for tests: `SimClock`, `SimWallClock(start)` (a wall clock following the `Clock` in scope), `SimRandom`, `world`, `net_world`, `drawn_world` and `drawn_net_world` (the same, drawing from the `Draw` in scope: in a `std::prop::check` the order of the tasks and each fault are inputs of the case; the body may panic), `disk_world` (`disk_root`, `disk_faults`, `lose_unsynced`), and with no world, over any `Fs`, `every_cut(make, run, check)` (the power cut at every file operation of `run` in turn, with every outcome the disk admits), `power_cut(n, how, body)` (one operation), `each_fault(run)` (fault injection: a test run with the first operation that may fail failing, then the second alone, and so on; `run` is given its `Fault`, `struck()` and `number()`) over `disk_faults(disk, body)` or a handler of a program's own that asks `Draw.fault`, `node`, `crash_point` and its effect `Crash`, `Network`, `Nodes`, `Disk`, `Draws` (`Seed`, `Search`, `Scope`; `Debug`) with the `Draw` handlers `Sampled` and `Searched` and the draw kinds `ORDER`, `DELAY`, `FAULT`, `SHORT`, `PAUSE`, `EVERY` |
| `std::signal` | Ctrl-C and the like as values: `signals(&[Interrupt, Terminate])` asks for some, `main` as a rule, and the `Signals` it answers tells the `next(until)`, a `SignalKind` (`Hangup`, `Interrupt`, `User1`, `User2`, `Terminate`, `WindowChange`; `number`, `exit_status`); keep it until the cleaning up is done, since dropping it gives each its default back. `raise(kind)` sends one, as a test does. The effect is `Interrupts`; its handlers `Blocking`, `Evented(slots())`, and `InTasks`, in a task of an executor of `Net`, whose others go on while it waits |
| `std::simd` | `Simd<T, N>` and `Mask<T, N>` and their methods, the vector built-ins (systems.md §18) |
| `std::slice` | the functions behind `s[i]`, `&s[lo..hi]` and `for x in s` on slices; `is_empty`; `iter` (double-ended), `iter_mut` (the `LendMut` cursor); `get`, `get_mut`, `get_range`, `get_range_mut`, `try_split_at` and `try_split_at_mut`, `None` out of bounds; `get_pair_mut(i, j)`, two elements mutable at once; and the algorithms over a view, which `s.m(…)` calls on a slice, an array or a `Buf`: `sort`, `sort_by`, `sort_by_key` (stable, in place, no allocation), `sort_with_scratch`, `sort_by_with_scratch` (stable, merging in the spare capacity of a `Buf` the caller keeps, two to four times as fast), `sort_by_cached_key` (each key made once), `sort_unstable`, `sort_unstable_by`, `sort_unstable_by_key` (introsort), `select_nth_unstable` (and `_by`, `_by_key`), `binary_search` (and `_by`, `_by_key`), `partition_point`, `equal_range` (and `_by`; the view of the equal elements), `contains`, `starts_with`, `ends_with`, `common_prefix_len`, `reverse`, `swap`, `fill`, `rotate_left`, `rotate_right`, `first`, `last` (and `_mut`), `split_first`, `split_last`, `split_at`, `split_at_mut`, `chunks`, `chunks_exact` (and `_mut`, `LendSliceMut` cursors), `chunk_by` (runs of neighbours that go together), `windows`, `is_sorted` (and `_by`, `_by_key`), `concat` (`concat_views` of a `&[&[T]]`) and `join` of buffers; a function needing an in-bounds argument has a `_checked` twin the method form calls under `Panic` |
| `std::str` | the methods of `Str`: `is_empty`; `chars` and `char_indices`, and their iterators `Chars` and `CharIndices`; `floor_char_boundary`, `ceil_char_boundary` (Rust 1.91's); `starts_with`, `ends_with`, `find`, `rfind`, `contains`, `strip_prefix`, `strip_suffix`, `split`, `splitn` (an `Iterator` of `&[u8]` pieces, `Split`, which live as long as the literal), `split_once`, `rsplit_once`, `lines` (`Lines`), `trim`, `trim_start`, `trim_end` (Unicode white space), `eq_ignore_ascii_case`, and, answering a `String` in any region, `repeat`, `replace`, `to_lowercase`, `to_uppercase`; the same over any UTF-8 bytes as `split_text`, `lines_text`, `trim_text`; a match of a UTF-8 needle starts and ends on character boundaries; `as_view`, the literal as a `std::string::Utf8View`, whose splits and trims answer views; `len`, `byte` and `as_bytes` are built-ins |
| `std::string` | `String`, an owned UTF-8 string in a region `r`, each method that grows it or makes one asking `Alloc in r` (`push(c: char)`, `insert`, `insert_str`, `pop`, `chars`, `char_indices`, `push_string` of a string in any region; `find`, `rfind`, `contains`, `starts_with`, `ends_with`, `strip_prefix`, `strip_suffix`, `split`, `splitn`, `split_once`, `rsplit_once`, `lines`, `trim`, `trim_start`, `trim_end`, each piece a `&[u8]` borrowing it; `repeat`, `replace`, `to_lowercase`, `to_uppercase` by Unicode's full case mapping; `truncate`, `remove`, `retain`, `drain` of a byte range, `split_off`, `replace_range(lo, hi, by)`, which inserts and removes too, each `false` or `None` off a character boundary where Rust panics; `shrink_to_fit`; within the spare capacity, whole or not at all and with no `Alloc`, `try_push` and `try_push_utf8`; `floor_char_boundary` and `ceil_char_boundary`, Rust 1.91's), `into_bytes`, its bytes in the buffer that held them, and `from_utf8`, the buffer's text with no copy or a `FromUtf8Error` that gives the buffer back; `from_utf8_bytes`, a copy; both say why bytes are not UTF-8 by a `Utf8Error` (Rust's: `valid_up_to`, `error_len`, `None` when the bytes end inside a sequence, and `Display` as `invalid utf-8 sequence of 1 bytes from index 3`), `from_utf8_lossy` (always a copy, U+FFFD for each maximal invalid subpart), `from_fmt` (a `Display` value's text, `String::from_fmt(f"…")`, Rust's `format!`: measured, then formatted into one allocation of its length), `Default` (empty); `Cow`, Rust's `Cow<'_, str>`, an enum matched as Rust's (`Borrowed`, a `&[u8]` uncopied, which takes the region it is expected in and asks no capability, and `Owned`, a `String`), with `from_utf8_lossy` borrowing UTF-8 input as Rust's `String::from_utf8_lossy` does, `as_bytes`, `is_borrowed`, `is_owned`, `into_owned`, `Display`, `Debug`; `join` of a `Buf<String>` with a separator, into any region; `Utf8View`, borrowed UTF-8 as Rust's `&str` (`Utf8View::new`, `Utf8View::prefix` of any bytes, and unchecked `Utf8View::of_str`, `Str::as_view` and `String::as_view`), `copy`, whose methods take it by value and answer views of what it borrows, never allocating: `get` and `split_at` (`None` off a character boundary), `is_char_boundary`, `floor_char_boundary`, `ceil_char_boundary`, `chars`, `char_indices`, `char_count`, and with a view as the pattern `find`, `rfind`, `contains`, `starts_with`, `ends_with`, `strip_prefix`, `strip_suffix`, `split_once`, `rsplit_once`, `split`, `splitn` (`Utf8Split`), `split_whitespace` (`Utf8Words`), `lines` (`Utf8Lines`), `trim`, `trim_start`, `trim_end`, each piece a view known UTF-8 with no second check, and `Display`; `String::push_utf8` appends a view and `push_view` and `try_push_view` (within the spare capacity) a run of one between two character boundaries, with no check; the trait `Display`, whose `fmt(&self) with Fmt` writes text by the effect `Fmt` (`tail put(s: Utf8View)`; `put_str`, `put_char`, `put_utf8_lossy`) and does nothing else, so a sink may format a value twice, which `Option` and `Result` have too (`Some(3)`, `Err(e)`); its sinks `String::push_fmt` (into the spare capacity, again after one `reserve` when short), `print` and `println` (one write up to 1 KiB, no `Alloc`), `eprint` and `eprintln` (the same to standard error, `Stderr`), `fit` (into a byte buffer when it fits, a device sink's first pass) and `render` (a window of the text from an offset, for a text longer than the buffer); `Formatted`, what `f"…"` builds; the views a hole's format specification makes (§1.6), `int_fmt` (`IntFmt`, over `FmtInt`, which every integer has: sign, `#`, `0`, radix), `float_fmt` (`FloatFmt`, over `FmtFloat`, `f32` and `f64`: sign, `0`, a precision rounded half to even on the exact value, `e`/`E`) and `padded` (`Padded`, any `Display`: fill, alignment, width, a precision cutting the text), each writing through `Fmt` with no allocation, a width measured by formatting once into a counting sink; `Spec { width, precision, align, fill, zeros, plus, prefix, form }`, each field with a default, the specification a program computes, whose `int(&n)`, `float(&x)` and `text(&x)` are those three; `put_f64` and `put_f32`, a float's shortest digits written into a byte slice in serde_json's layout (`1e16`, `0.00001`, `123.0`), and `put_f64_plain`, `put_f32_plain` and the `Display` value `plain(x)` in Rust's `{}` layout, never an exponent (`10000000000000000`, `0.00000015`, `1`); into a `Buf<u8>`: `append_fmt(&mut out, f"…")`, the handler `ToBuf(&mut out)` of `Fmt`; separators: `joined(&xs, ", ")`, a value to print, and `put_joined(it, ", ", \|x\| …)` |
| `std::sync` | for tasks that wait on each other: `Notify`, no notification lost to a task cancelled while it waits, and `notified_timeout(d)`, `false` once `d` passed; `Channel<T>`, bounded, its values owning memory or not (`T: drops {Alloc}`; queued ones destroyed with the channel), `send` and `recv` waiting, `recv_timeout(d)` waiting at most `d` (`RecvTimeoutError`: `Timeout`, `Closed`), `try_send` and `try_recv` never (`TrySendError`: `Full(v)`, `Closed(v)`; `TryRecvError`: `Empty`, `Closed`), `len`, `is_empty`, `capacity`, `is_closed`, a value or room a cancelled waiter leaves going to the next one; `Watch<T>`; `Semaphore`, permits handed to waiting tasks oldest first (`acquire_permit` and `try_acquire_permit`, answering a `linear` `Permit` that `release` gives back and an abort past it releases, held across waits; `acquire`, `try_acquire`, `release`, `available_permits`, `with_permit(f)` for an `f` that does not wait), none lost to a task cancelled while it waits |
| `std::task` | the effect `Tasks` (`spawn`, `yield_now`, parking, `park_timeout(w, d)` with a deadline, and a task group's `open`, `spawn_in`, `join`, `close` and `cancel`), `Pool`, the work-stealing executor, the fork-join `with Scope(open()) { fork(\|\| …) }`, whose tasks may borrow what is bound outside the `with`, which ends once they have (`Fork` for a helper that forks into its caller's scope; its `cancel_scope()` cancels the scope's tasks, each at its next suspension, and the `with` still waits), `race(&js[..])`, the first value a scope's tasks set, the rest then cancelled, and `race_within(d, &js[..])`, the same or `None` once `d` has passed, and `Join<T>`, a task's result, owning memory or not (`T: drops {Free}`): declared before the executor's `with`, set by the task (`spawn(\|\| a.set(v))`) and taken by `a.join()`, which waits for it; `join_all(&js[..])`, every value in order into a `Buf` in any region, and `join_any(&js[..])`, the first set, `Some((i, v))` |
| `std::tempdir` | `TempDir`, a directory that removes itself with all that is in it when it is dropped: `TempDir::new(&parent)`, `dir`, `name`, `persist(to)`, which syncs what is in it, nothing having been before, and gives it a name to stay under, and `close`, which answers the removal's error |
| `std::term` | output for a person at a terminal: `Style` (`Style::new().fg(Red).bold()`, `Color` the 16 names and `Indexed(n)`), a value whose `paint(&x)` prints anywhere, nests, and off (`when(false)`) writes only `x`, `paint_bytes(&mut out, b)` for text in no encoding; `colors(Terminal.stdout())`, whether to paint (`NO_COLOR`, `FORCE_COLOR`, `TERM`), and `columns(Terminal.stdout())`, the window's width where there is one (`COLUMNS`, else 80); `printable(&x)`, text of others with nothing a terminal obeys, and `cut_middle(&x, columns)`, the same in a width; `StatusLine`, a progress line written over (`set`, `clear`, `keep`) |
| `std::test` | `assert`, `assert_eq`, `assert_ne` (by value, row `Panic, Free`), `assert_eq_ref` (by borrow, row `Panic`), `assert_items` (two slices of any element), `assert_some`, `assert_ok`, `assert_err` (each answering the payload), `assert_none`, `assert_contains` (a byte view in another), `assert_near` (floats within a tolerance), `expect_panic` (the panic's message), `assert_no_alloc` (what a closure answers where every allocation is refused), `each_alloc_refused(make, op, check)` (`op` stopped at each of its allocations in turn, and what it left checked), `assert_text(got, want)` (a value's `Display` text), `assert_lines(got, want)` (against a literal laid out as the code around it, a golden text; a failure is a diff), `each_row(rows, check)` (a table test: every row is checked, and the failure lists each that failed) |
| `std::text` | where a byte offset is, for a message: `position(text, at)`, a `Position` (`line`, `column`, both from 1, the column in characters; prints as `2:6`), and `LineIndex::new(text)` for many offsets (`position`, `line_of`, `line`, `start`, `len`) |
| `std::time` | the effect `Clock` (`now`, `sleep`, in nanoseconds under every handler; `default migrates`, so a bare `with Clock` in a `pub fn` admits every executor, whose clock may resume a sleeper on another thread, and `std::sim::SimClock`), served in a program with no executor by `BlockingClock`; the effect `WallClock` (`now`, nanoseconds since 1970, a capability as `Clock` is), served by `SystemClock` (the host's; in the simulated world 2001-09-09T01:46:40Z plus the device clock) or `std::sim::SimWallClock`, which `std::calendar::Timestamp::now` reads; `Duration`, a signed span of nanoseconds (±292 years, `MIN` is `-MAX`): `from_nanos` … `from_hours` and `from_secs_f64` saturating, each with a `checked_` twin, `as_nanos`, `as_micros`, `as_millis`, `as_secs` (toward zero), `subsec_nanos`, `as_secs_f64`, `checked_`/`saturating_` `add`, `sub`, `mul`, the trapping `add`, `sub`, `mul`, `div` (by a nonzero `Int`), `checked_div`, `div_duration`, `neg`, `abs`, `Display` as `1.5s`, `250ms`, `2h3m4.5s` and `parse` back (Go's grammar), `Debug` as Rust's `{:?}` (`120s`, `1.000000001s`, `1.5µs`; a negative span `-` and its magnitude's text) and `debug_rounded(p)` (`DebugRounded`) as Rust's `{:.p?}`, rounded half to even; `Instant` (`now`, `after(d)`, a deadline, and `left()`, what is left of one or `None`, `elapsed`, `duration_since`, signed, `checked_`/`saturating_` `add` and `sub`) and `sleep`, `sleep_until`; `ParseError` (`Malformed(i)`, `OutOfRange(i)`), which `parse` and `std::calendar`'s parsers answer. Dates and times of day are `std::calendar`'s |
| `std::thread` | the thread that code runs on, through `Threads`: `set_name(b"web")` and `pin(&[2, 3])` for it and every thread it starts later, an executor's too, `cpus()` (the numbers of the CPUs it may run on) and `cpu_count()`, how many workers to give an executor, which a container's CPU limit lowers; the module's example is a server with an `Evented` of one worker for each CPU. The ops `Threads.stack_size(bytes)`, for the branches of each `par` and so an executor's workers from then on, and `Threads.threads_refused()` need no `use` |
| `std::toml` | TOML 1.1 as the `toml` (1.2) and `toml_edit` (0.25) crates read and write it: `parse` (the root `Table` in any region, or a `TomlError`, the same first error as a `copy` value, bytes that are not UTF-8 one too: `message()`, `span()`, `line()`, `column()`, `Display` one line, `show(text)` the crate's caret rendering); `Value` (`String`, `Integer`, `Float`, `Boolean`, `Datetime`, `Array`, `Table`; `as_str` … `as_table`, `type_str`, `unexpected` (serde's `Unexpected`, for `std::json::DataError` messages), `==` as maps, `Clone`, Rust's derived `Debug`), `Item` and `Entry` (with their byte `Span`s, for a typed reader's own errors: `ReadError::new(message, span, text)`, of a message of any type), `Array`, `Table` (text order behind a hash index: `get`, `get_mut`, `get_entry`, `contains_key`, `insert`, `get_or_insert`, `get_or_insert_with`, `get_or_insert_from` (a borrowed `Utf8View` key, its `String` made only on a miss), `remove`, `entries`), `Datetime` (`Date`, `Time`, `Offset`; `parse`, `Display`); `to_string_pretty`; `push_string_value`, `push_key`, `push_float` (`toml_writer`'s forms); `Document` (`parse`, `insert` of a root key as `DocumentMut::insert`, every other byte kept, `as_bytes`, `to_string`); `to_json`, `value_to_json` (`serde_json::to_value` of a table) |
| `std::tuple` | the tuple types behind `(A, B)` |
| `std::ucd` | Unicode properties beyond `std::unicode`'s, from the Unicode Character Database at the same version: `general_category` (a `GeneralCategory`), `script` and `script_extensions` (a `Script`, by `Script::from_name`), `age`, the UAX #29 breaks `grapheme_cluster_break`, `word_break`, `sentence_break`, every binary property (`BinaryProperty::from_name(b"Emoji")`, `contains`), simple case folding (`simple_fold`, and `fold_orbit`, `fold_overlaps`, `next_folded` for a case-insensitive class) and `is_word_char` (`\w`); and a regex's `\p{…}` classes by name, as the regex-syntax crate resolves them, loose matching and its errors included: `class(b"Greek")`, `class_by_value(b"sc", b"Grek")`, `perl_word`, `perl_digit`, `perl_space`, each a `Class` whose `ranges()` iterates sorted `(char, char)` ranges; a lookup is a binary search over static tables, nothing allocates |
| `std::unicode` | Unicode properties and case mappings of a `char` beyond ASCII, as Rust's `char` methods answer them in the pinned toolchain's Unicode version: `is_alphabetic`, `is_whitespace`, `is_numeric`, `is_alphanumeric`, `is_lowercase`, `is_uppercase`, and `to_lowercase`, `to_uppercase`, each a `CaseMapping`, an iterator over the one to three characters it holds inline (`'ß'` uppercases to `SS`), so nothing allocates |
| `std::utf16` | UTF-16 units of text: `utf16_len(b)` and `utf16_offset(b, units)`, an offset in bytes as one in units and back, as a language server's columns are; `encode_utf16(b)` and `decode_utf16(units)`, iterators, a lone surrogate an `Err` |
| `std::utf8` | UTF-8 validation, 16 to 64 bytes at a time (the Keiser–Lemire check, `pshufb` where the build has it): `valid_up_to` (the longest UTF-8 prefix, which `String::from_utf8` asks for), `block_ok` (one `std::scan` block of a view, for a codec validating as it scans), and the byte-at-a-time `seq_at`, `subpart_at`, `seq_len` and `walk`; `char_at`, the character at an offset and its width; `chars_lossy`, the characters of any bytes, U+FFFD for each maximal invalid subpart (Rust's `from_utf8_lossy(b).chars()`, no allocation), `char_count` (how many it yields) and `floor_char_boundary`, `ceil_char_boundary` (Rust 1.91's on UTF-8; over any bytes, where `chars_lossy` starts a character) |
| `std::width` | display width in terminal columns, as the unicode-width crate gives it at the same Unicode version: `char_width` (`None` for a control), `str_width` over UTF-8 bytes with the emoji ZWJ, modifier, flag, keycap and presentation sequences and the script ligatures counted as the crate counts them, and the `_cjk` forms, where an East Asian Ambiguous character is 2 |
| `std::wire` | binary data in byte buffers: appenders onto a `Buf<u8>` in any region (`put_u8`, `put_u16_le` … `put_u64_be`, their signed twins, `put_f32_le` … `put_f64_be`, LEB128 `put_varint`, `put_sleb128` and zigzag `put_zigzag`, `varint_len`, 24- and 48-bit fields by `put_uint_le(out, v, n)`, a varint-length-prefixed `put_bytes`, and `put_prefixed`, which writes a body and then its length before it, as a `Prefix` says) and `Cursor`, reads from a `&[u8]` that move past what they read (`get_u8` … `get_f64_be`, `get_varint`, `get_bytes`, `take`, `align`, `rest`, and `sub`, a cursor over a nested record) and answer `None` or a `WireError` (`Short`, `Overlong`, `Overflow`; `Debug` as the variant) where Rust's `bytes::Buf` panics; `WriteCursor`, the same writes into a `&mut [u8]` with no `Alloc`, a `WriteError` (`Full`, `TooLong`) where one does not fit |
| `std::zone` | time zones, over `std::calendar`: `TimeZone` (`load(&zones, name)`, a file of the system's database beneath a `Dir`; `system(&etc, &zones)`, the machine's, by `TZ` or `/etc/localtime`; `from_tzif(bytes)`, `from_posix(b"EST5EDT,M3.2.0,M11.1.0")`, `fixed(offset)`), whose `at(t)` is a moment as its clocks show it, `period(t)` that offset with `dst` and a name (`EDT`), and `resolve(date, time)` the way back, a `Resolved`: `Once(t)`, `Twice { earlier, later }` for the hour read twice or `Skipped { earlier, later, change }` for the one never read, with `compatible()`, the choice iCalendar and java.time make. Every failure is a `ZoneError`, `BadVariable` among them, which shows `TZ` and what is wrong with it. No zone is built in: the rules change several times a year |

**Showing values and checking them** (`std::debug`, `std::test`). A failed assertion shows each side by `Debug`, as Rust's `{:?}` writes it: strings quoted and escaped, byte views as byte string literals, a type of your own by `impl Debug for T = DeriveDebug;` (a variant without its enum's name, as Rust's derive writes it). `debugged(&x)` puts that text in any `Display` sink. Two texts of several lines, or two values longer than a screen's line or so, are shown by the lines that differ, `-` before the left's and `+` before the right's, with the line's number, a few lines around, and a `^` under what differs in a line that changed. The difference is looked for in the first 16 KiB of each; two that agree so far are shown by how they begin. `assert_eq` takes its operands by value and drops them, so its row has `Free`; where the values must survive the check, or the function has no `Free` (one generic over a region `r`, its row `Alloc in r`), `assert_eq_ref(&a, &b)` compares borrows. `assert_ok(r)` answers `r`'s value, so a test states the shape it expects and goes on with it.

```weir
use std::buf::{Buf};
use std::cmp::{Reverse, clamp};
use std::debug::{Debug, DeriveDebug};
use std::default::{Default, DeriveDefault};
use std::string::{println};
use std::test::{assert_eq, assert_ok};

struct Request {
    path: &[u8],
    retries: u8,
    tags: Buf<Str>,
}

impl Debug for Request = DeriveDebug;

struct Limits {
    depth: usize,
    name: Str,
}

impl Default for Limits = DeriveDefault;

fn port(b: &[u8]) -> Result<u16, Str> {
    if b == b"80" { Ok(80) } else { Err("not a port") }
}

fn main() with Alloc, Stdout, Panic {
    let tags: Buf<Str> = Buf::new();
    tags.push("a \"tag\"");
    let r = Request { path: b"/index\r\n", retries: 3, tags };
    println(f"{r:?}");
    let l: Limits = Limits::default();
    assert_eq(l.depth, clamp(0, 0, 8));
    assert_eq(assert_ok(port(b"80")), 80);
    assert_eq(Reverse(1) > Reverse(2), true);
    assert_eq(port(b"8080"), Ok(8080));
}

//> Request { path: b"/index\r\n", retries: 3, tags: ["a \"tag\""] }
//> outcome: halt "assert_eq failed: left Err(\"not a port\"), right Ok(8080)" at 36:5
//> trace: fatal:assert_eq failed: left Err("not a port"), right Ok(8080)
```

**Scanning bytes** (`std::scan`, docs/systems.md §18.8). A text format's fast path reads 64 bytes at a time: `for blk in blocks(b, from, fill)` visits a view's whole blocks, then its tail, whose lanes past the end are `fill`; each test of a `Block` answers a `u64` whose bit `k` is byte `blk.at + k`, never set for a lane past the end, and `for k in bits(m)` visits a mask's set positions, lowest first. The searches (`find(b, from, c)` is `memchr`) answer an offset, or `b.len()` when nothing matches. No vector type appears, and the loops compile to one compare and one `pmovmskb` per register (`pcmpeqb` at the x86-64 baseline, `vpcmpeqb` with `--target-cpu x86-64-v3`). Each search installs `Widest` itself, so a default build runs it at the widest level the CPU has, after testing its first blocks inline at the build's own; its `_in` form (`find_in`, `find2_in`, `find3_in`, `rfind_in`, `find_lt_in`, `skip_while_in`, `count_in`) declares `Isa` instead, for a loop of many searches under one `Widest` (docs/idioms.md §9).

```weir
use std::scan::{ByteClass, bits, blocks, skip_while};
use std::string::{println};

fn main() with Stdout, Panic {
    let line = b"  GET /index.html HTTP/1.1\r\n";
    let space = ByteClass::of(b" \t").expect("an ASCII set");
    let start = skip_while(line, 0, space);
    println(f"the method starts at {start}");
    for blk in blocks(line, start, b' ') {
        for k in bits(blk.eq(b' ')) { println(f"a space at {blk.at + k}") };
    }
}

//> the method starts at 2
//> a space at 5
//> a space at 17
//> outcome: value ()
//> trace:
```

**Binary data** (`std::wire`). The appenders write a value's bytes onto a `Buf<u8>` (`put_u32_be(&mut out, v)`); a `Cursor::new(b)` reads them back in order. A fixed-width read with too few bytes left answers `None`, a varint or a length-prefixed byte string `Err(Short)`, and a failed read leaves the cursor where it was. Varints are LEB128, seven bits a byte, lowest first; a value past 64 bits is `Overflow` and a redundant last byte `Overlong`, so each value has one encoding. A signed number is `put_zigzag` (protobuf's) or `put_sleb128` (DWARF's and WebAssembly's). `get_bytes` and `take(n)` answer views of the input, which outlive the cursor's next reads; `sub(n)` answers the next `n` bytes and a cursor over them alone, for a record inside another. A length that is known only once its body is written is `put_prefixed(&mut out, U32Le, |out| …)`, and a `WriteCursor::new(&mut packet)` writes into bytes the caller has, `Err(Full)` where they end. No row of the module has `Panic`.

```weir
use std::buf::{Buf};
use std::wire::{Cursor, Short, Overlong, put_u32_be, put_varint, put_zigzag, put_bytes};

fn main() -> Int with Alloc {
    let out: Buf<u8> = Buf::new();
    put_u32_be(&mut out, 0xcafe);
    put_varint(&mut out, 300);
    put_zigzag(&mut out, -2);
    put_bytes(&mut out, b"hi");
    let c = Cursor::new(out.as_bytes());
    let tag = c.get_u32_be() ?? 0;
    let big = c.get_varint().unwrap_or(0);
    let neg = c.get_zigzag().unwrap_or(0);
    let s = c.get_bytes().unwrap_or(b"");
    if c.get_varint() == Err(Short) { event("end") };
    if Cursor::new(b"\x80\x00").get_varint() == Err(Overlong) { event("overlong") };
    Int::from(tag) +% big.wrap::<Int>() +% Int::from(neg) +% s.len().wrap::<Int>()
}

//> outcome: value 52266
//> trace: end, overlong
```

**Base64** (`std::base64`, RFC 4648). An `Alphabet` is `Standard` (`+` and `/`, padded with `=`) or `UrlSafe` (`-` and `_`, never padded): `a.encode(b, &mut out)` appends the encoding of `b` to a `Buf<u8>`, and `a.decode(t, &mut out)` the bytes `t` encodes, or answers a `DecodeError` naming the first byte that cannot stand and why (`InvalidByte(i)`, `InvalidPadding(i)`, `InvalidLength(n)`, `TrailingBits(i)`), with `out` as it was. Decoding is strict, so a byte string has one encoding; `a.encoded_len(n)` and `a.decoded_len(n)` size a buffer. Where the caller has the bytes to write in, `a.encode_slice(b, &mut dst)` and `a.decode_slice(t, &mut dst)` need no `Alloc`, and `a.decode_in_place(&mut t)` decodes a text over itself. Input that comes in pieces goes through `a.encoder()` or `a.decoder()`: `update(piece, &mut out)` for each, cut anywhere, then `finish(&mut out)`, with the bytes and the error of the whole. Both run 24 bytes or 32 letters per vector step (one `vpshufb` per lookup with `--target-cpu x86-64-v3`, two `pshufb` at x86-64-v2) and the rest a byte at a time.

```weir
use std::base64::{Standard, UrlSafe};
use std::buf::{Buf};
use std::string::{println};

fn main() with Alloc, Stdout, Panic {
    let text: Buf<u8> = Buf::new();
    Standard.encode(b"\xfbWeir", &mut text);
    let url: Buf<u8> = Buf::new();
    UrlSafe.encode(b"\xfbWeir", &mut url);
    println(f"{text} {url}");
    let back: Buf<u8> = Buf::new();
    Standard.decode(text.as_bytes(), &mut back).expect("an encoding decodes");
    println(f"{back.len()} bytes");
    if let Err(e) = Standard.decode(b"+1d=aXI=", &mut back) { println(f"{e}") };
}

//> +1dlaXI= -1dlaXI
//> 5 bytes
//> misplaced base64 padding at 3
//> outcome: value ()
//> trace:
```

**Digests, encodings and random draws** (`std::hash`, `std::hex`, `std::percent`, `std::rand`). `sha256(b)` answers a `[u8; 32]` and `crc32(crc, b)` folds a checksum over pieces of a stream; `hmac::<Sha256>(key, msg)` makes a tag, and a check of one that was received is `mac.verify(tag)`, whose time does not depend on where the two differ. `Lower.encode` and `QUERY_COMPONENT.encode` append to a `Buf<u8>` in the caller's region, and decoding is strict (a lone `%` is `InvalidEscape(i)`). Randomness comes from the `Random` in scope: `with XoshiroRandom(Xoshiro::seed(42)) { … }` is a seeded generator whose sequence is the same on every target, `below(6)` has no modulo bias, and `shuffle` permutes a `Buf` of owned values in place.

```weir
use std::buf::{Buf};
use std::hash::{Hmac, Sha256, crc32, hmac, sha256};
use std::hex::{Lower};
use std::percent::{QUERY_COMPONENT};
use std::rand::{Xoshiro, XoshiroRandom, below, shuffle};
use std::string::{println};

fn main() with Alloc, Stdout, Panic {
    let digest: Buf<u8> = Buf::new();
    Lower.encode(&sha256(b"abc")[..8], &mut digest);
    println(f"sha256 {digest}… crc32 {crc32(0, b"123456789")}");
    let tag = hmac::<Sha256>(b"key", b"message");
    let mac: Hmac<Sha256> = Hmac::new(b"key");
    mac.update(b"mess");
    mac.update(b"age");
    println(f"tag ok: {mac.verify(&tag)}");
    let q: Buf<u8> = Buf::new();
    QUERY_COMPONENT.encode(b"a&b=c d", &mut q);
    let back: Buf<u8> = Buf::new();
    QUERY_COMPONENT.decode(q.as_bytes(), &mut back).expect("an encoding decodes");
    println(f"{q} {back}");
    with XoshiroRandom(Xoshiro::seed(42));
    let deck: Buf<Int> = Buf::new();
    for i in 0..5 { deck.push(i) };
    shuffle(&mut deck);
    println(f"die {1 + below(6)}, deck {deck[0]} {deck[1]} {deck[2]} {deck[3]} {deck[4]}");
}

//> sha256 ba7816bf8f01cfea… crc32 3421780262
//> tag ok: true
//> a%26b%3Dc%20d a&b=c d
//> die 5, deck 0 4 1 2 3
//> outcome: value ()
//> trace:
```

**The wall clock** (`std::time::WallClock`, `std::calendar::Timestamp::now`). The date and time is a capability, as the monotonic clock is: `Timestamp::now()` needs `WallClock` in the row, which `SystemClock` serves from the host (`with SystemClock { … }`, needing `Sys`) and `std::sim::SimWallClock(start)` from `start` plus the `Clock` in scope, so a test sets the date and moves it with its sleeps. The wall clock may jump; a span is measured with `Clock` and `Instant`, a moment to show or to store with `WallClock`. `std::env::vars()` lists the environment as `(name, value)` pairs of bytes, an entry with no `=` skipped, and `program()` is `argv[0]`.

```weir
use std::calendar::{Timestamp};
use std::sim::{SimClock, SimWallClock};
use std::string::{println};
use std::time::{Duration, WallClock, sleep};

fn stamp() with WallClock, Stdout {
    println(f"{Timestamp::now()}")
}

fn main() with Stdout, Panic {
    let t = Timestamp::parse_rfc3339(b"2026-11-26T18:20:41Z").expect("a timestamp");
    with SimClock(0);
    with SimWallClock(t);
    stamp();
    sleep(Duration::from_secs(90));
    stamp()
}

//> 2026-11-26T18:20:41Z
//> 2026-11-26T18:22:11Z
//> outcome: value ()
//> trace:
```

**Metadata, links and listings** (`std::fs`). `dir.metadata(path)` follows a link and `symlink_metadata` does not; a `Metadata` is decoded once from the device's record and is `copy`: `file_type()` is a `FileType` (`File`, `Directory`, `Symlink`, `Fifo`, `CharDevice`, `BlockDevice`, `Socket`), `len`, `permissions()` (`readonly`, `mode`: the permission bits, where Rust's `PermissionsExt::mode` is the whole `st_mode`), the times `modified`, `accessed`, `changed`, `created` as `Result<Timestamp, ErrorKind>` (`Unsupported` where the file system keeps no birth time), and Unix's `dev`, `ino`, `nlink`, `uid`, `gid`. `try_exists` answers `Ok(false)` for a missing name and the error for one it cannot reach; there is no `exists() -> Bool`, which reads an error as absence (Rust's regret, hence its `Path::try_exists`). `read_dir` lists each `DirEntry`'s name with its kind from the listing, no second call per name; `symlink(original, link)` makes a link and `read_link` reads one. Every path stays beneath its `Dir`: an absolute one, a `..` past it or a link whose target leaves it is `LeavesDirectory` (`EXDEV`, which a rename between two file systems mounted beneath the `Dir` answers as `CrossesDevices`), a chain longer than 40 `FilesystemLoop`. `glob_in` takes each name's kind from the listing and does not descend through a link with `**`; `write_atomic` refuses a directory before it writes, and through a link replaces the file the link names, keeping the link.

```weir
use std::buf::{Buf};
use std::fs::{DirEntry};
use std::memfs::{MemFs, MemTree, root};
use std::string::{println};

fn tour() with MemTree, Alloc portable, Stdout, Panic {
    let dir = root().expect("the tree's root");
    dir.write_all(b"notes.txt", b"twelve bytes").expect("writes");
    dir.mkdir(b"src").expect("makes");
    dir.symlink(b"notes.txt", b"latest").expect("links");
    let m = dir.metadata(b"latest").expect("follows the link");
    println(f"{m.file_type():?} {m.len()} bytes, read-only {m.permissions().readonly()}");
    let l = dir.symlink_metadata(b"latest").expect("the link itself");
    let target: Buf<u8> = dir.read_link(b"latest").expect("a link");
    println(f"{l.file_type():?} to {target}");
    let entries: Buf<DirEntry> = dir.read_dir().expect("lists");
    for e in entries.iter() { println(f"{e.file_name()}: {e.file_type():?}") };
    println(f"gone: {dir.try_exists(b"gone").expect("a missing name is no error")}");
}

fn main() with Alloc, Loopback, Stdout, Panic {
    with MemFs(slots()) { tour() }
}

//> File 12 bytes, read-only false
//> Symlink to notes.txt
//> latest: Symlink
//> notes.txt: File
//> src: Directory
//> gone: false
//> outcome: value ()
//> trace:
```

**A deadline on a socket** (`std::net`). Every operation that waits for a peer takes the instant it ends at last, `until: Option<Instant>`: `None` waits as long as it takes, and at `Some(t)` a wait answers `Err(TimedOut)`. `accept`, `connect`, `recv`, `send`, `recv_from` and `send_to` have then moved nothing and may be asked again; `recv_exact` and `send_all` pass the instant to each round, and one that ends so leaves a connection good only for closing. It is an instant and not a span, so one bounds a connect, its retries, the request and the answer (`let until = Some(Instant::after(limit));`), where a limit on each `recv` would let a peer that sends a byte a minute hold a server for ever. What can complete does, however late: an instant that has passed tries once, and does not end a loop of `recv`s whose peer always has more ready, which counts its bytes or asks the clock (`until.left()`). Under `std::sim::net_world` the instant is the world's.

**Datagrams and names** (`std::net`). `UdpSocket::bind(addr)`, `send_to(b, addr, until)` and `recv_from(&mut b, until)`, which answers a `Datagram { from, len, cut }`: `cut` when it was longer than `b`, whose rest is lost. `resolve(name, port, &mut addrs, until)` appends a host name's addresses. A test names its hosts in the `Network` it gives `net_world`, `hosts: "127.0.0.2 db"`, and how many datagrams of a hundred are lost, doubled or overtaken, `lose`, `twice` and `swap`.

**Half-closing a socket** (`std::net`). `s.shutdown(Shutdown::Write)` sends end of stream while the socket still receives, the half-close of a request and its response, as Rust's `TcpStream::shutdown`; `Read` and `Both` are the other two, an enum where C passes `SHUT_WR`. `local_addr` and `peer_addr` answer a `std::ip::SocketAddr`; `Listener::bind` on port 0 binds one the system picks, which `local_addr` then names.

**Waiting with a deadline** (`std::task`, `std::sync`). `Tasks.park_timeout(w, d)` parks the task until its key is woken (`true`) or `d` has passed (`false`), and a wake the executor answered is never lost to the timer; `Notify::notified_timeout(d)` and `Channel::recv_timeout(d)` (`Err(Timeout)` or `Err(Closed)`) wait with it. On `weir run`'s and `weir test`'s default path the simulated device completes timers earliest deadline first, as a real backend does, and its clock moves to each one's deadline (a 1 µs `Clock.sleep`'s sender sends before a 1 s `recv_timeout` times out; a stop does not cancel a timer already in flight there); `weir explore` also runs the other orders, submission order among them. `std::sim`'s worlds let no time pass in a timed park, which answers at once, so these waits sleep out the rest of `d` there: the world's clock moves and its other tasks run, and the wait learns of a value or a notification that came meanwhile at its deadline. A deadline on a socket's `recv`, and a `timeout(d, f)` around any call, are not in std: the first needs the receive cancelled where it waits, the second a task of its own and a cancel of that task alone.

**What a searched simulation proves** (docs/systems.md §21.18). `weir explore` over a world whose draws are `Draws::Search(f)` or `Draws::Scope(f, kinds)` runs every history with at most `f` rare arms, each of a kind `kinds` adds up (`ORDER` another completion or task order than the oldest first, `DELAY` a full latency, `FAULT` a failed op or `sync`, a short count, a crash point or a cut, `SHORT` a short count's size other than one byte, `PAUSE` a preemption; `Search(f)` is `Scope(f, EVERY)`), every other draw at its common answer. A clean pass proves only that no such history of that program on those inputs reaches a failure it checks: not that one with a rare arm more, or with a kind left out, passes, nor anything the model does not draw (a crash inside an op, a partition of any set of links, a disk's other failure modes), so a pass is stated with its budget and scope; a failure's `coin:` path replays exactly under `weir run --coins`, and natively unless it pauses a task. A *crash* (`crash_point` in a `node`) ends that node's process and settles its own page cache only: each write it made that no `sync` made durable is lost, kept or, the file's last, torn, while other processes' unsynced writes stay, and a `sync` that answered `Ok` keeps every earlier write to the file. A *failed sync* (`Network.fail`, `Disk.fail`) answers `Err(InputOutputError)` at its completion and dooms what it was to make durable; no retry recovers it. A *cut* (`Network.cut`) isolates one node from the others for `cut` ticks while the test's own tasks still reach it; its stalled ops then fail `ConnectionReset`.

```weir
use std::buf::{Buf};
use std::map::{HashMap};
use std::string::{println};

fn main() with Alloc, Stdout, Panic {
    let words: Buf<Str> = Buf::new();
    words.push("pear");
    words.push("fig");
    words.push("pear");
    let counts: HashMap<Str, Int> = HashMap::new();
    for w in &words {
        let seen = counts.get(w).copied() ?? 0;
        counts.insert(*w, seen + 1);
    }
    let n = counts.get("pear").copied().unwrap();
    println(f"{words.len()} words, pear {n} times");
}

//> 3 words, pear 2 times
//> outcome: value ()
//> trace:
```
