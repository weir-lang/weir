// arena_parse: an arithmetic-expression parser over a 64 KiB buffer, building boxed nodes in
// a bump arena. Each round parses the buffer into a fresh arena, evaluates the tree with
// wrapping i64 arithmetic and releases the arena. The arena mirrors the Weir runtime's
// chunk policy (rt.c): 4096-byte minimum chunks, a 16-byte header, sizes rounded to 8,
// chunks doubling from the previous chunk's size up to 1 MiB (a larger request gets exactly
// header + request), and the rest of a full chunk abandoned.
// Weir twin: bench/kernels/arena_parse/arena_parse.weir.

use std::cell::{Cell, RefCell};
use std::ptr;

const LEN: usize = 65536;
const ROUNDS: u64 = 400;
const CHUNK_MIN: usize = 4096;
const CHUNK_MAX: usize = 1 << 20;
const HEADER: usize = 16;

enum Node<'a> {
    Num(i64),
    Add(&'a NodeCell<'a>, &'a NodeCell<'a>),
    Mul(&'a NodeCell<'a>, &'a NodeCell<'a>),
}

struct NodeCell<'a> {
    node: Node<'a>,
}

struct Arena {
    chunks: RefCell<Vec<Vec<u64>>>,
    last_size: Cell<usize>,
    cur: Cell<*mut u8>,
    end: Cell<*mut u8>,
}

impl Arena {
    fn new() -> Arena {
        Arena {
            chunks: RefCell::new(Vec::new()),
            last_size: Cell::new(0),
            cur: Cell::new(ptr::null_mut()),
            end: Cell::new(ptr::null_mut()),
        }
    }

    // rt.c `arena_refill_impl`: the new chunk serves this request first.
    fn refill(&self, size: usize) -> *mut u8 {
        let need = size.max(8).next_multiple_of(8);
        let grow = (2 * self.last_size.get()).min(CHUNK_MAX);
        let total = (HEADER + need).max(grow).max(CHUNK_MIN);
        self.last_size.set(total);
        let mut chunk = vec![0u64; total / 8];
        let base = chunk.as_mut_ptr() as *mut u8;
        self.chunks.borrow_mut().push(chunk);
        // SAFETY: `base + HEADER + need <= base + total`, inside the chunk just allocated.
        unsafe {
            self.cur.set(base.add(HEADER + need));
            self.end.set(base.add(total));
        }
        // SAFETY: `base + HEADER` is inside the chunk.
        unsafe { base.add(HEADER) }
    }

    // rt.c `arena_bump`: bump if the rounded request fits, else refill.
    fn bump(&self, size: usize) -> *mut u8 {
        let n = size.next_multiple_of(8);
        let cur = self.cur.get();
        if !cur.is_null() && (self.end.get() as usize) - (cur as usize) >= n {
            // SAFETY: `cur + n <= end`, inside the current chunk.
            unsafe { self.cur.set(cur.add(n)) };
            cur
        } else {
            self.refill(n)
        }
    }

    fn alloc<'a>(&'a self, cell: NodeCell<'a>) -> &'a NodeCell<'a> {
        let p = self.bump(std::mem::size_of::<NodeCell>()) as *mut NodeCell<'a>;
        // SAFETY: `p` is 8-aligned and has room for one `NodeCell`; chunks never move
        // because their heap buffers stay put while the outer Vec grows.
        unsafe {
            p.write(cell);
            &*p
        }
    }
}

fn lcg(x: u64) -> u64 {
    x.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407)
}

fn emit_num(buf: &mut [u8], pos: &mut usize, x: &mut u64) {
    *x = lcg(*x);
    let digits = (*x % 3) as usize + 1;
    for _ in 0..digits {
        *x = lcg(*x);
        buf[*pos] = b'0' + (*x % 10) as u8;
        *pos += 1;
    }
}

fn fill(buf: &mut [u8]) -> usize {
    let mut pos = 0usize;
    let mut x: u64 = 1;
    emit_num(buf, &mut pos, &mut x);
    while pos + 4 <= LEN {
        x = lcg(x);
        buf[pos] = if x % 3 == 0 { b'+' } else { b'*' };
        pos += 1;
        emit_num(buf, &mut pos, &mut x);
    }
    pos
}

fn parse_num(buf: &[u8], pos: &mut usize) -> i64 {
    let mut v: i64 = 0;
    while *pos < buf.len() && buf[*pos].is_ascii_digit() {
        v = v.wrapping_mul(10).wrapping_add((buf[*pos] - b'0') as i64);
        *pos += 1;
    }
    v
}

fn parse_term<'a>(ar: &'a Arena, buf: &[u8], pos: &mut usize) -> &'a NodeCell<'a> {
    let mut acc = ar.alloc(NodeCell { node: Node::Num(parse_num(buf, pos)) });
    while *pos < buf.len() && buf[*pos] == b'*' {
        *pos += 1;
        let rhs = ar.alloc(NodeCell { node: Node::Num(parse_num(buf, pos)) });
        acc = ar.alloc(NodeCell { node: Node::Mul(acc, rhs) });
    }
    acc
}

fn parse_expr<'a>(ar: &'a Arena, buf: &[u8], pos: &mut usize) -> &'a NodeCell<'a> {
    let mut acc = parse_term(ar, buf, pos);
    while *pos < buf.len() && buf[*pos] == b'+' {
        *pos += 1;
        let rhs = parse_term(ar, buf, pos);
        acc = ar.alloc(NodeCell { node: Node::Add(acc, rhs) });
    }
    acc
}

fn eval(c: &NodeCell) -> i64 {
    match &c.node {
        Node::Num(v) => *v,
        Node::Add(l, r) => eval(l).wrapping_add(eval(r)),
        Node::Mul(l, r) => eval(l).wrapping_mul(eval(r)),
    }
}

fn main() {
    let mut buf = [0u8; LEN];
    let n = fill(&mut buf);
    let mut checksum: i64 = 0;
    for _ in 0..ROUNDS {
        let ar = Arena::new();
        let mut pos = 0usize;
        let root = parse_expr(&ar, &buf[..n], &mut pos);
        checksum = checksum.wrapping_add(eval(root));
    }
    println!("outcome: value {checksum}");
}
