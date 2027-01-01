# Memory: parsers, trees, graphs, containers, arenas, allocators

Parts: a parser, its tree, a container and an allocator in one program; "Rules this program rests on"; "Links, cycles, depth"; "Two fields at once".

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
    // `free` and `resize`, as `up` answers them.
    ..up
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
- A handler of `Alloc` answers `alloc`, `free` and `resize`, by a clause each or by `..up` for the rest. To count, write through `mut live: &mut Int` and add `Panic` to its row: `for Alloc in up with up: Alloc, Panic`.
- Code that must not touch the heap is `fn mix(…) within realtime`; `std::alloc::FixedBuffer(&mut bytes, 0)` serves it from an array.

## Links, cycles, depth

| The objects | Write |
|---|---|
| a tree built, read and dropped, its depth bounded | an `enum` of `Box` and `Buf`, as above |
| a tree only read in order, such as a document | one `Buf` of nodes in the order they open, each with the index after its last descendant: a pass is a loop |
| links up, across or round: a graph, a DOM, the objects of an interpreter | a `Table<NodeId, Node>` of `std::id` that owns the nodes; a link is a `NodeId`, which is `copy` |
| parts shared and never changed | `rc(x)`; a cycle of them is never freed |

A walk of a `Box` tree is a recursion, and a hundred thousand levels can end the stack, `halt "stack overflow"`. Where input decides the depth, refuse more than some hundreds of levels in the parser, or keep places and a list of what is still to visit, as `size` does.

A node taken out leaves its row: assign an empty node there, which drops what the old one owned, and give the row out again from a `Buf` of free ones. A link kept from before then names another node, and the checker cannot tell: take links out with the node, or count each row's uses beside the row and in the link.

```weir
use std::buf::{Buf};
use std::id::{DeriveId, Id, Table};
use std::string::{String, println};

// A place in `Tree::nodes`: `copy`, so links may go up, down and round.
struct NodeId(pub u32): copy;

impl Id for NodeId = DeriveId;

struct Node {
    name: String,
    parent: Option<NodeId>,
    children: Buf<NodeId>,
}

struct Tree {
    nodes: Table<NodeId, Node>,
}

impl Tree {
    fn add(&mut self, parent: Option<NodeId>, name: Str) -> NodeId with Alloc, Panic {
        let node = Node { name: String::from_str(name), parent, children: Buf::new() };
        let id = self.nodes.push(node);
        if let Some(p) = parent { self.nodes.at_mut(p).children.push(id) };
        id
    }

    // The names from the root down to `id`.
    fn path(&self, id: NodeId) -> String with Alloc, Panic {
        let node = self.nodes.at(id);
        let text = node.parent.map(|p| self.path(p)) ?? String::new();
        text.push_fmt(f"/{node.name}");
        text
    }

    // How many nodes are beneath `id`, itself among them. No depth of tree can end the stack.
    fn size(&self, id: NodeId) -> usize with Alloc, Panic {
        let todo = Buf::from_slice(&[id]);
        let n = 0;
        while let Some(id) = todo.pop() {
            n += 1;
            todo.extend_from_slice(&self.nodes.at(id).children)
        };
        n
    }
}

fn main() with Alloc, Panic, Stdout {
    let tree = Tree { nodes: Table::new() };
    let root = tree.add(None, "src");
    let check = tree.add(Some(root), "check");
    let loans = tree.add(Some(check), "loans");
    tree.add(Some(root), "main");
    println(f"{tree.path(loans)} {tree.size(root)}")
}

//> /src/check/loans 4
//> outcome: value ()
//> trace:
```

## Two fields at once

The checker keeps two fields apart in a loop and in the arguments of one call, not through a closure, nor through a `let` that borrows an element.

| | |
|---|---|
| `for &x in &self.bag { self.seen.add(x) }`; `self.note(x)` there, where `note` writes other fields | accepted |
| `join(&self.bag, &mut self.seen)` | accepted |
| `each(&self.bag, \|x\| self.seen.add(x))`, `self.bag.retain(\|x\| self.seen.has(*x))` | R-Loan, a `let` for each field or not |
| `let l = &mut self.rows[i]; l.a.extend_from_slice(&l.b)` | R-Loan |
| `for &x in self.view() { … }`, a method that answers `&self.bag` | R-Loan at a write of any field: name the field |

Instead, in this order: a `for` loop; a free function given the two fields, with the closure inside it, `fn sort(order: &mut Buf<usize>, by: &[u32]) with Panic { order.sort_by(|a, b| by[*b] < by[*a]) }`; a method of the element, `self.rows[i].join()`; a count in a local, stored after the call; `let bag = take(&mut self.bag);` (`std::default`), the work, `self.bag = bag`.

A function given two references that answers one is taken to borrow both. `fn word(text: &[u8], at: &mut usize) -> &{text} [u8]` borrows `text` alone, so a second call leaves the first word usable; in a method write `&{self} T`. A field leaves a struct you own by a pattern, `let Lexer { tokens, .. } = lexer;`, not by `lexer.tokens`.
