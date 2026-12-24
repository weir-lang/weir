# Memory: parsers, trees, containers, arenas, allocators

Every `Box`, `Buf`, `String`, map and struct that holds one lives in a region. A type that names none is in its caller's region, and `Alloc` in a row serves that one region: with a plain `with Alloc` a function allocates wherever its caller chose. That is enough for most functions.

Name the region in three cases: the function also installs an arena of its own; its result outlives that arena; or the type is a container whose methods must work wherever the value lives. Then the region stands in all of these places:

- the parameter, `fn depths<r>(…)` or `impl<T: owned + drops {Alloc}, r> Names<T> in r`;
- the type, `Buf<Int> in r`, `Buf<Node in r> in r` for elements that own memory too;
- the row, `with Alloc in r`; a handler too: `handler Keep<r>(out: &mut Buf<Int> in r) for Log with Alloc in r`;
- the `let` of each local in it: `let out: Buf<Int> in r = Buf::new();`. Without `in r` it belongs to the innermost arena.

In `main` the region is `heap`: `with Alloc in heap`, `let all: Buf<Int> in heap = Buf::new();`.

```weir
use std::buf::{Buf};
use std::cmp::{max};
use std::iter::{Iterator};
use std::result::{catch};
use std::string::{String, println};
use std::test::{assert, assert_eq};

enum Kind: copy {
    Word,
    Quote,
    Open,
    Close,
}

struct Token: copy {
    kind: Kind,
    text: &[u8],
    at: usize,
}

// A function of the text, not a method: what it answers borrows the text and nothing else. Its
// error is the place of a byte that starts no token.
fn lex(text: &[u8]) -> Result<Buf<Token>, usize> with Alloc, Panic {
    let tokens: Buf<Token> = Buf::new();
    let i = 0;
    while i < text.len() {
        let at = i;
        i += 1;
        let kind = match text[at] {
            b' ' | b'\n' => continue,
            b'\'' => Quote,
            b'(' => Open,
            b')' => Close,
            b'a'..=b'z' => {
                while i < text.len() && text[i] is b'a'..=b'z' { i += 1 };
                Word
            },
            _ => return Err(at),
        };
        tokens.push(Token { kind, text: &text[at..i], at })
    }
    Ok(tokens)
}

// A tree owns its parts by `Box` and `Buf`. Nothing here speaks of a region: the nodes go to
// whatever `Alloc` the caller installed.
enum Item {
    Name { at: usize, len: usize },
    Quoted(Box<Item>),
    List(Buf<Item>),
}

// It owns its tokens: a struct whose `&mut self` methods grow one field while another is a borrow
// is refused at every such call. What a method answers holds places, not text.
struct Parser {
    tokens: Buf<Token>,
    next: usize,
}

impl Parser {
    fn peek(&self) -> Option<Kind> {
        Some(self.tokens.as_slice().get(self.next)?.kind)
    }

    // A mistake is thrown as a place; `read` catches it once.
    fn item(&mut self) -> Item with Alloc, Panic, Throw<usize> {
        let t = self.tokens.as_slice().get(self.next).copied() ?? throw(self.end());
        self.next += 1;
        match t.kind {
            Word => Name { at: t.at, len: t.text.len() },
            Quote => Quoted(Box::new(self.item())),
            Open => {
                let items: Buf<Item> = Buf::new();
                while !(self.peek() is Some(Close)) { items.push(self.item()) };
                self.next += 1;
                List(items)
            },
            Close => throw(t.at),
        }
    }

    fn end(&self) -> usize {
        match &self.tokens[..] {
            [.., t] => t.at +| t.text.len(),
            [] => 0,
        }
    }
}

fn read(text: &[u8]) -> Result<Item, usize> with Alloc, Panic {
    let parser = Parser { tokens: lex(text)?, next: 0 };
    catch(|| parser.item())
}

fn depth(item: &Item) -> usize {
    match item {
        Name { .. } => 0,
        Quoted(inner) => depth(inner),
        List(items) => {
            let most = 0;
            for x in items { most = max(most, depth(x)) }
            most +| 1
        },
    }
}

// A phase in an arena: the whole tree goes at once. The result is the caller's: its region `r` is
// in the row, in the type and on the `let`, so it can grow while `scratch` is installed.
fn depths<r>(texts: &[Str]) -> Buf<Result<usize, usize>> in r with Alloc in r, Panic {
    let out: Buf<Result<usize, usize>> in r = Buf::new();
    for text in texts {
        let scratch = arena();
        with scratch { out.push(read(text.as_bytes()).map(|item| depth(&item))) }
    }
    out
}

// A container of the program's own that serves any region, and its iterator: a slice and a place.
// `owned` stands on every `T`: without it a `T` may hold a borrow, and each field counts as borrowed
// from the others.
struct Names<T> {
    all: Buf<T>,
}

impl<T: owned + drops {Alloc}, r> Names<T> in r {
    fn new() -> Names<T> in r with Alloc in r {
        Names { all: Buf::new() }
    }

    fn add(&mut self, x: T) -> usize with Alloc in r {
        self.all.push(x);
        self.all.len()
    }

    fn iter(&self) -> NamesIter<T> {
        NamesIter { all: &self.all, at: 0 }
    }
}

struct NamesIter<T> {
    all: &[T],
    at: usize,
}

impl<T: owned> Iterator for NamesIter<T> {
    type Item = &T;

    fn next(&mut self) -> Option<&T> {
        let all = self.all;
        let x = all.get(self.at)?;
        self.at = self.at +| 1;
        Some(x)
    }
}

// An allocator over the one around it, which it calls `up`: it grants `left` allocations, then
// ends its `with` with `false`.
handler Quota(mut left: Int) for Alloc in up -> Bool with up: Alloc {
    fallible fn alloc(layout) {
        let left = self.left;
        if left <= 0 { abort(false) };
        self.left = left - 1;
        up.alloc(layout)
    }
    fn free(m) {
        up.free(m)
    }
    fn resize(m, layout) {
        up.resize(m, layout)
    }
}

fn main() with Alloc, Panic, Stdout {
    println(f"{depths(&["a", "(a '(b) (c (d)))", "(a ?", "(a"]):?}")
}

// Each allocation refused in turn: nothing is half done.
#[test]
fn a_refused_name_is_not_added() with Alloc, Panic {
    let names: Names<String> = Names::new();
    for granted in 0..10 {
        let before = names.all.len();
        let done = with Quota(granted) {
            names.add(String::from_str("ada"));
            true
        };
        assert_eq(names.all.len(), if done { before + 1 } else { before })
    }
    assert(0 < names.all.len(), "some name was added");
    for name in names.iter() { assert_eq(name.as_bytes(), b"ada") }
}

//> [Ok(0), Ok(3), Err(3), Err(2)]
//> outcome: value ()
//> trace:
```

## Rules this program rests on

- Under `with scratch` the innermost `Alloc` is the arena's. A collection made outside grows inside only if its region is named as above; else it is R-Home (`argument 1 is in region …`).
- What is in an arena lives until the arena's local ends, not until the `with` does: `let tree = with scratch { parse(text) };` may be read after the block.
- `arena()` in a `pub fn` wants an allocator that does not fail: `with Alloc {alloc: tail}`.
- Write a tree with `Box` and `Buf`, as above. `Ref<Node>` and `alloc_ref(scratch, Node { … })`, for nodes with several parents, put a region in every signature, and an `&Arena` beside `&mut self` is refused (R-Loan, R-Home).
- A clone (`x.clone()`, `resize`) of a type parameter uses the plain `Alloc`, so a container in a named region takes a closure that makes the value, or does not clone.
- Dropping a value that owns memory needs `Free` in the row; `Alloc` includes it. A method that drops a `T` has it too, and `T: drops {Free}`; one that also allocates has `Alloc` and `T: drops {Alloc}`. A bound may name only what the row holds.
- A handler of `Alloc` writes all three of `alloc`, `free` and `resize`. To count, write through `mut live: &mut Int` and add `Panic` to its row: `for Alloc in up with up: Alloc, Panic`.
- Code that must not touch the heap is `fn mix(…) within realtime`; `std::alloc::FixedBuffer(&mut bytes, 0)` serves it from an array.
