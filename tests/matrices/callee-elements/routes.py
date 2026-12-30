#!/usr/bin/env python3
"""Route matrix of decisions 16981 and 16984: a store between the parts of one argument, where the
parts are a collection's elements, and a store of an element handed alone. The element `G { a:
&mut p, b: &x }` stores `b` in `a`; the elements `&mut p` and `&mut q` lead to storage of their own,
each of one borrow, and the callee stores what `q` holds in `p`. Then what is borrowed is written
and `p` read (`bad`), or not (`ok`).

Subject rules: R-Loan R-Escape R-Store W-ClosureBorrow R-Dyn R-HandOut

usage: routes.py --emit DIR (writes DIR/callee-elements-<row>.weir); `just matrices callee-elements`
checks every program and runs the monitors over the accepted ones (scripts/matrices.py,
tests/matrices/list.txt).

Program `<set>-<route>-<via>-<end>.weir`:
  set     `one` an element handed alone, `two` a store between two elements.
  route   how the callee gets them: ONE and TWO, by the call's text.
  via     `own` the borrow is of a local's box, `thr` of one reached through an `&mut`.
  end     `bad` the box is replaced before `p` is read, `ok` it is not.
"""
import os, re, sys

ONE_HEAD = """use std::buf::{Buf};
struct G { a: &mut &Int, b: &Int }
struct T { p: &Int }
struct W { v: [G; 1] }
struct Bs { v: Buf<G> }
fn put(g: &mut G) { *g.a = g.b }
fn putv(g: G) { *g.a = g.b }
fn all(k: &mut [G]) { for e in &mut *k { put(e) } }
fn alld(k: &mut [G]) { for e in &mut *k { *e.a = e.b } }
fn mv(b: &mut [&mut &Int]) { let it = b.iter_mut(); if let Some(e) = it.next() { if let Some(f) = it.next() { **e = **f } } }
fn mvb(b: &mut Buf<&mut &Int>) { let it = b.iter_mut(); if let Some(e) = it.next() { if let Some(f) = it.next() { **e = **f } } }
fn mva(b: [&mut &Int; 2]) { let [e, f] = b; *e = *f }
fn mvt(b: &mut [&mut T]) { let it = b.iter_mut(); if let Some(e) = it.next() { if let Some(f) = it.next() { e.p = f.p } } }
fn mv2(b: &mut [&mut &Int]) { mv(&mut *b) }
fn ap<X, F: Fn(X) -> ()>(f: F, x: X) with F::E { f(x) }
fn run<F: Fn() -> ()>(f: F) with F::E { f() }
effect Op { fn gv(b: [&mut &Int; 2]); fn gb(b: &mut [&mut &Int]); }
handler Hh for Op { fn gv(b) { let [e, f] = b; *e = *f } fn gb(b) { mv(b) } }
fn vop(b: [&mut &Int; 2]) with Op { gv(b) }
trait Tr { fn tr(self); }
struct A2 { v: [&mut &Int; 2] }
impl Tr for A2 { fn tr(self) { let [e, f] = self.v; *e = *f } }
fn gt<X: Tr>(x: X) { x.tr() }
"""
TWO_HEAD = """use std::map::{HashMap};
use std::buf::{Buf};
struct T { p: &Int }
struct Sl { v: &mut [&mut &Int] }
struct Bh { v: Buf<&mut &Int> }
struct Lt { r: &mut Sl }
struct Mx { m: Mutex<Sl> }
enum Es { V(&mut [&mut &Int]), N }
fn two(e: &mut &Int, f: &mut &Int) { *e = *f }
fn mv(b: &mut [&mut &Int]) { if b.len() > 1 { two(&mut *b[0], &mut *b[1]) } }
fn mvd(b: &mut [&mut &Int]) { if b.len() > 1 { let q = &0; { let e = &mut b[1]; q = **e }; let d = &mut b[0]; **d = q } }
fn mvp(b: &mut [&mut &Int]) { match b { [e, f] => two(&mut **e, &mut **f), _ => () } }
fn mvb(b: &mut Buf<&mut &Int>) with Panic { if b.len() > 1 { two(&mut *b[0], &mut *b[1]) } }
fn mvbs(b: &mut Buf<&mut &Int>) { mv(&mut b[..]) }
fn mvt(b: &mut [&mut T]) { if b.len() > 1 { two(&mut b[0].p, &mut b[1].p) } }
fn mvs(b: Sl) { mv(&mut *b.v) }
fn mvsm(b: &mut Sl) { mv(&mut *b.v) }
fn mvh(b: &mut Bh) with Panic { mvb(&mut b.v) }
fn mvl(b: Lt) { mvsm(b.r) }
fn mve(b: Es) { match b { V(s) => mv(s), N => () } }
fn deep(b: &mut [&mut &Int]) { mv(&mut *b) }
fn ap<X, F: Fn(X) -> ()>(f: F, x: X) with F::E { f(x) }
fn apu<X>(f: fn(X), x: X) { f(x) }
fn apd(f: Box<dyn Fn(&mut [&mut &Int]) -> ()>, x: &mut [&mut &Int]) with Alloc { f(x) }
effect Op { fn gm(b: &mut [&mut &Int]); fn gs(b: Sl); }
handler Hh for Op { fn gm(b) { mv(b) } fn gs(b) { mvs(b) } }
fn vop(b: &mut [&mut &Int]) with Op { gm(b) }
fn vops(b: Sl) with Op { gs(b) }
trait Tr { fn tr(&mut self); fn td(&mut self) { self.tr() } }
impl Tr for Sl { fn tr(&mut self) { mv(&mut *self.v) } }
fn gt<X: Tr>(x: &mut X) { x.td() }
fn gv<X: Tr>(x: X) { x.td() }
fn run<F: Fn() -> ()>(f: F) with F::E { f() }
struct Ds { v: &mut [&mut &Int] } drop { mv(&mut *self.v) }
effect Ev { fn hit(); }
handler Hs(mut s: Sl) for Ev { fn hit() { mvsm(&mut self.s) } }
handler Hf(mut s: Sl) for Ev { fn hit() { } finally { mvsm(&mut self.s) } }
fn lk(b: Sl) with Lock { let m = mutex(b); m.with_lock(|s| { mvsm(s) }) }
fn lkm(m: &Mutex<Sl>) with Lock { m.with_lock(|s| { mvsm(s) }) }
fn tup(b: &mut [(Int, &mut &Int)]) { if b.len() > 1 { two(&mut *b[0].1, &mut *b[1].1) } }
fn nest(b: &mut Buf<Buf<&mut &Int>>) with Panic { for e in &mut *b { mvb(e) } }
fn opts(b: &mut Buf<Option<&mut &Int>>) { let l: Option<&Int> = None; for e in &mut *b { if let Some(r) = e { if let Some(q) = l { **r = q } else { l = Some(**r) } } } }
fn vals(m: &mut HashMap<Int, &mut &Int>) { let l: Option<&Int> = None; for e in m.values_mut() { if let Some(q) = l { **e = q } else { l = Some(**e) } } }
"""
# A route: its capabilities, the code between the box and its replacement, and the read.
ONE = {
    'it-arr': ('Alloc, Panic',
        'let z = 0; let p = &z; { let k = [G { a: &mut p, b: &*x }]; for e in &mut k { put(e) } }',
        '*p'),
    'it-arr-d': ('Alloc, Panic',
        'let z = 0; let p = &z; { let k = [G { a: &mut p, b: &*x }]; for e in &mut k { *e.a = e.b } }',
        '*p'),
    'it-arr-re': ('Alloc, Panic',
        'let z = 0; let p = &z; { let k = [G { a: &mut p, b: &*x }]; for e in &mut k { put(&mut *e) } }',
        '*p'),
    'it-arr-r': ('Alloc, Panic',
        'let z = 0; let p = &z; { let k = [G { a: &mut p, b: &*x }]; let r = &mut k; for e in &mut *r { put(e) } }',
        '*p'),
    'it-buf': ('Alloc, Panic',
        'let z = 0; let p = &z; { let k = Buf::new(); k.push(G { a: &mut p, b: &*x }); for e in &mut k { put(e) } }',
        '*p'),
    'it-sl': ('Alloc, Panic',
        'let z = 0; let p = &z; { let k = [G { a: &mut p, b: &*x }]; for e in &mut k[..] { put(e) } }',
        '*p'),
    'it-iter': ('Alloc, Panic',
        'let z = 0; let p = &z; { let k = [G { a: &mut p, b: &*x }]; for e in k[..].iter_mut() { put(e) } }',
        '*p'),
    'it-fe': ('Alloc, Panic',
        'let z = 0; let p = &z; { let k = [G { a: &mut p, b: &*x }]; k[..].iter_mut().for_each(|e| put(e)) }',
        '*p'),
    'idx': ('Alloc, Panic',
        'let z = 0; let p = &z; { let k = [G { a: &mut p, b: &*x }]; put(&mut k[0]) }',
        '*p'),
    'idx-e': ('Alloc, Panic',
        'let z = 0; let p = &z; { let k = [G { a: &mut p, b: &*x }]; let e = &mut k[0]; put(e) }',
        '*p'),
    'idx-buf': ('Alloc, Panic',
        'let z = 0; let p = &z; { let k = Buf::new(); k.push(G { a: &mut p, b: &*x }); put(&mut k[0]) }',
        '*p'),
    'fld': ('Alloc, Panic',
        'let z = 0; let p = &z; { let k = W { v: [G { a: &mut p, b: &*x }] }; for e in &mut k.v { put(e) } }',
        '*p'),
    'fldb': ('Alloc, Panic',
        'let z = 0; let p = &z; { let k = Buf::new(); k.push(G { a: &mut p, b: &*x }); let s = Bs { v: k }; for e in &mut s.v { put(e) } }',
        '*p'),
    'pop': ('Alloc',
        'let z = 0; let p = &z; { let k = Buf::new(); k.push(G { a: &mut p, b: &*x }); if let Some(e) = k.pop() { putv(e) } }',
        '*p'),
    'all': ('Alloc, Panic',
        'let z = 0; let p = &z; { let k = [G { a: &mut p, b: &*x }]; all(&mut k[..]) }',
        '*p'),
    'alld': ('Alloc, Panic',
        'let z = 0; let p = &z; { let k = [G { a: &mut p, b: &*x }]; alld(&mut k[..]) }',
        '*p'),
    'opt': ('Alloc',
        'let z = 0; let p = &z; { let k = Some(G { a: &mut p, b: &*x }); if let Some(e) = &mut k { put(e) } }',
        '*p'),
    'box': ('Alloc',
        'let z = 0; let p = &z; { let k = Box::new(G { a: &mut p, b: &*x }); put(&mut *k) }',
        '*p'),
    'get': ('Alloc, Panic',
        'let z = 0; let p = &z; { let k = [G { a: &mut p, b: &*x }]; if let Some(e) = k[..].get_mut(0) { put(e) } }',
        '*p'),
    'last': ('Alloc, Panic',
        'let z = 0; let p = &z; { let k = [G { a: &mut p, b: &*x }]; let it = k[..].iter_mut(); if let Some(e) = it.next() { put(e) } }',
        '*p'),
    'two': ('Alloc, Panic',
        'let z = 0; let p = &z; { let z2 = 0; let o2 = &z2; let k = [G { a: &mut p, b: &*x }, G { a: &mut o2, b: &z2 }]; for e in &mut k { put(e) } }',
        '*p'),
    'nest': ('Alloc, Panic',
        'let z = 0; let p = &z; { let k = [[G { a: &mut p, b: &*x }]]; for r in &mut k { for e in &mut *r { put(e) } } }',
        '*p'),
    'mvmv': ('Alloc, Panic',
        'let z = 0; let p = &z; let q = &*x; { let v = [&mut p, &mut q]; mv(&mut v[..]) }',
        '*p'),
    'mvmv2': ('Alloc, Panic',
        'let z = 0; let p = &z; let q = &*x; { let v = [&mut p, &mut q]; mv2(&mut v[..]) }',
        '*p'),
    'mvmvb': ('Alloc, Panic',
        'let z = 0; let p = &z; let q = &*x; { let v = Buf::new(); v.push(&mut p); v.push(&mut q); mvb(&mut v) }',
        '*p'),
    'mvapm': ('Alloc, Panic',
        'let z = 0; let p = &z; let q = &*x; { let v = [&mut p, &mut q]; ap(|b: &mut [&mut &Int]| mv(b), &mut v[..]) }',
        '*p'),
    'mvrun': ('Alloc, Panic',
        'let z = 0; let p = &z; let q = &*x; { let v = [&mut p, &mut q]; run(|| mv(&mut v[..])) }',
        '*p'),
    'mvhereit': ('Alloc, Panic',
        'let z = 0; let p = &z; let q = &*x; { let v = [&mut p, &mut q]; let it = v[..].iter_mut(); if let Some(e) = it.next() { if let Some(f) = it.next() { **e = **f } } }',
        '*p'),
}
TWO = {
    'mv': ('Alloc, Panic',
        'let z = 0; let p = &z; let q = &*x; { let v = [&mut p, &mut q]; mv(&mut v[..]) }',
        '*p'),
    'mvd': ('Alloc, Panic',
        'let z = 0; let p = &z; let q = &*x; { let v = [&mut p, &mut q]; mvd(&mut v[..]) }',
        '*p'),
    'mvp': ('Alloc, Panic',
        'let z = 0; let p = &z; let q = &*x; { let v = [&mut p, &mut q]; mvp(&mut v[..]) }',
        '*p'),
    'deep': ('Alloc, Panic',
        'let z = 0; let p = &z; let q = &*x; { let v = [&mut p, &mut q]; deep(&mut v[..]) }',
        '*p'),
    'mvb': ('Alloc, Panic',
        'let z = 0; let p = &z; let q = &*x; { let v = Buf::new(); v.push(&mut p); v.push(&mut q); mvb(&mut v) }',
        '*p'),
    'mvbs': ('Alloc',
        'let z = 0; let p = &z; let q = &*x; { let v = Buf::new(); v.push(&mut p); v.push(&mut q); mvbs(&mut v) }',
        '*p'),
    'mvh': ('Alloc, Panic',
        'let z = 0; let p = &z; let q = &*x; { let v = Buf::new(); v.push(&mut p); v.push(&mut q); let h = Bh { v }; mvh(&mut h) }',
        '*p'),
    'mvs': ('Alloc, Panic',
        'let z = 0; let p = &z; let q = &*x; { let v = [&mut p, &mut q]; mvs(Sl { v: &mut v[..] }) }',
        '*p'),
    'mvsm': ('Alloc, Panic',
        'let z = 0; let p = &z; let q = &*x; { let v = [&mut p, &mut q]; let s = Sl { v: &mut v[..] }; mvsm(&mut s) }',
        '*p'),
    'mvl': ('Alloc, Panic',
        'let z = 0; let p = &z; let q = &*x; { let v = [&mut p, &mut q]; let s = Sl { v: &mut v[..] }; mvl(Lt { r: &mut s }) }',
        '*p'),
    'mve': ('Alloc, Panic',
        'let z = 0; let p = &z; let q = &*x; { let v = [&mut p, &mut q]; mve(V(&mut v[..])) }',
        '*p'),
    'ap': ('Alloc, Panic',
        'let z = 0; let p = &z; let q = &*x; { let v = [&mut p, &mut q]; ap(|b: &mut [&mut &Int]| mv(b), &mut v[..]) }',
        '*p'),
    'aps': ('Alloc, Panic',
        'let z = 0; let p = &z; let q = &*x; { let v = [&mut p, &mut q]; ap(|b: Sl| mvs(b), Sl { v: &mut v[..] }) }',
        '*p'),
    'apd2': ('Alloc, Panic',
        'let z = 0; let p = &z; let q = &*x; { let v = [&mut p, &mut q]; ap(|b: &mut [&mut &Int]| { if b.len() > 1 { two(&mut *b[0], &mut *b[1]) } }, &mut v[..]) }',
        '*p'),
    'apu': ('Alloc, Panic',
        'let z = 0; let p = &z; let q = &*x; { let v = [&mut p, &mut q]; apu(|b: &mut [&mut &Int]| mv(b), &mut v[..]) }',
        '*p'),
    'apdy': ('Alloc, Panic',
        'let z = 0; let p = &z; let q = &*x; { let v = [&mut p, &mut q]; apd(Box::new(|b: &mut [&mut &Int]| mv(b)), &mut v[..]) }',
        '*p'),
    'op': ('Alloc, Panic',
        'let z = 0; let p = &z; let q = &*x; { let v = [&mut p, &mut q]; with Hh { gm(&mut v[..]) } }',
        '*p'),
    'ops': ('Alloc, Panic',
        'let z = 0; let p = &z; let q = &*x; { let v = [&mut p, &mut q]; with Hh { gs(Sl { v: &mut v[..] }) } }',
        '*p'),
    'vop': ('Alloc, Panic',
        'let z = 0; let p = &z; let q = &*x; { let v = [&mut p, &mut q]; with Hh { vop(&mut v[..]) } }',
        '*p'),
    'vops': ('Alloc, Panic',
        'let z = 0; let p = &z; let q = &*x; { let v = [&mut p, &mut q]; with Hh { vops(Sl { v: &mut v[..] }) } }',
        '*p'),
    'gt': ('Alloc, Panic',
        'let z = 0; let p = &z; let q = &*x; { let v = [&mut p, &mut q]; let s = Sl { v: &mut v[..] }; gt(&mut s) }',
        '*p'),
    'gv': ('Alloc, Panic',
        'let z = 0; let p = &z; let q = &*x; { let v = [&mut p, &mut q]; gv(Sl { v: &mut v[..] }) }',
        '*p'),
    'run': ('Alloc, Panic',
        'let z = 0; let p = &z; let q = &*x; { let v = [&mut p, &mut q]; run(|| mv(&mut v[..])) }',
        '*p'),
    'runs': ('Alloc, Panic',
        'let z = 0; let p = &z; let q = &*x; { let v = [&mut p, &mut q]; let s = Sl { v: &mut v[..] }; run(|| mvsm(&mut s)) }',
        '*p'),
    'loc': ('Alloc, Panic',
        'let z = 0; let p = &z; let q = &*x; { let v = [&mut p, &mut q]; let h = || mv(&mut v[..]); h() }',
        '*p'),
    'ds': ('Alloc, Panic',
        'let z = 0; let p = &z; let q = &*x; { let v = [&mut p, &mut q]; let _d = Ds { v: &mut v[..] }; () }',
        '*p'),
    'hs': ('Alloc, Panic',
        'let z = 0; let p = &z; let q = &*x; { let v = [&mut p, &mut q]; with Hs(Sl { v: &mut v[..] }) { hit() } }',
        '*p'),
    'hf': ('Alloc, Panic',
        'let z = 0; let p = &z; let q = &*x; { let v = [&mut p, &mut q]; with Hf(Sl { v: &mut v[..] }) { hit() } }',
        '*p'),
    'lk': ('Alloc, Panic, Lock',
        'let z = 0; let p = &z; let q = &*x; { let v = [&mut p, &mut q]; lk(Sl { v: &mut v[..] }) }',
        '*p'),
    'lkm': ('Alloc, Panic, Lock',
        'let z = 0; let p = &z; let q = &*x; { let v = [&mut p, &mut q]; let m = mutex(Sl { v: &mut v[..] }); lkm(&m) }',
        '*p'),
    'here': ('Alloc, Panic',
        'let z = 0; let p = &z; let q = &*x; { let v = [&mut p, &mut q]; if v[..].len() > 1 { let s = &mut v[..]; if s.len() > 1 { two(&mut *s[0], &mut *s[1]) } } }',
        '*p'),
    'mvt': ('Alloc, Panic',
        'let z = 0; let p = T { p: &z }; let q = T { p: &*x }; { let v = [&mut p, &mut q]; mvt(&mut v[..]) }',
        '*p.p'),
    'tup': ('Alloc, Panic',
        'let z = 0; let p = &z; let q = &*x; { let v = [(1, &mut p), (2, &mut q)]; tup(&mut v[..]) }',
        '*p'),
    'nest': ('Alloc, Panic',
        'let z = 0; let p = &z; let q = &*x; { let v = Buf::new(); v.push(&mut p); v.push(&mut q); let w = Buf::new(); w.push(v); nest(&mut w) }',
        '*p'),
    'opts': ('Alloc, Panic',
        'let z = 0; let p = &z; let q = &*x; { let v = Buf::new(); v.push(Some(&mut q)); v.push(Some(&mut p)); opts(&mut v) }',
        '*p'),
}


def used(head, main):
    """The items of `head`, one a line, that `main` names, directly or through another."""
    items = head.splitlines()
    names = [re.search(r"\b(?:fn|struct|effect|trait|impl(?:<.*?>)?|handler|enum) (\w+)", i) for i in items]
    text, keep = main, set()
    while True:
        words = set(re.findall(r"\w+", text))
        new = {k for k, n in enumerate(names) if k not in keep and (n is None or n[1] in words)}
        # A trait's impl goes with its type and its trait; a variant names its enum.
        new |= {k for k, i in enumerate(items) if k not in keep and i.startswith("enum") and words & set(re.findall(r"[A-Z]\w*", i))}
        # An op is named without its effect, a method without its trait.
        new |= {k for k, i in enumerate(items) if k not in keep and i.startswith(("effect", "trait"))
                and words & set(re.findall(r"fn (\w+)", i))}
        if not new:
            return "".join(items[k] + "\n" for k in sorted(keep))
        keep |= new
        text += "\n".join(items[k] for k in new)


def programs():
    for name, head, routes in (("one", ONE_HEAD, ONE), ("two", TWO_HEAD, TWO)):
        for route, (caps, body, read) in routes.items():
            for via in ("own", "thr"):
                code, end = body, "x = Box::new(9); "
                if via == "thr":
                    code, end = "let mx = &mut x; " + body.replace("&*x", "&**mx"), "*mx = Box::new(9); "
                for last, wrote in (("bad", end), ("ok", "")):
                    main = f"fn main() -> Int with {caps} {{ let x = Box::new(1); {code}; {wrote}{read} }}"
                    yield f"callee-elements-{name}-{route}-{via}-{last}.weir", f"{used(head, main)}{main}\n"


def main():
    if len(sys.argv) != 3 or sys.argv[1] != "--emit":
        sys.exit(__doc__)
    os.makedirs(sys.argv[2], exist_ok=True)
    for name, text in programs():
        with open(os.path.join(sys.argv[2], name), "w") as f:
            f.write(text)


main()
