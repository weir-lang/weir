#!/usr/bin/env python3
"""Route matrix of decision 17040 (R-Footprint clause 11): code under a mutex's lock writes through
the `&mut` the payload holds. `m` holds `Tz { z: &mut w, n: 0 }`, `p = &**w` is taken beside it, and
the route runs code that gets the payload.

Subject rules: R-Loan R-Escape R-NoReentry R-Home R-Spawn

usage: routes.py --emit DIR (writes DIR/lock-writes-<row>.weir); `just matrices lock-writes` checks
every program and runs the monitors over the accepted ones (scripts/matrices.py,
tests/matrices/list.txt).

Program `<route>-<does>-<end>.weir`:
  route   how the code is reached: ROUTES, by its text (`W` is what it does with `t: &mut Tz`).
  does    `write` replaces the box `p` borrows, `read` reads it, `beside` writes the payload's `n`.
  end     `use` reads `p` after, `over` does not.
"""
import os, re, sys

ITEMS = """struct Tz { z: &mut &mut Box<Int>, n: Int }
struct Mm { m: Mutex<Tz>, n: Int }
struct Hm { m: &Mutex<Tz> }
fn hz(t: &mut Tz) with Alloc { W }
fn wz(m: &Mutex<Tz>) with Alloc, Lock { m.with_lock(|t| { W }) }
fn wz2(m: &Mutex<Tz>) with Alloc, Lock { wz(m) }
fn wh(h: Hm) with Alloc, Lock { wz(h.m) }
fn wm(s: &Mm) with Alloc, Lock { wz(&s.m) }
fn ap(m: &Mutex<Tz>, f: fn(&mut Tz)) with Lock { m.with_lock(f) }
fn run<F: Fn() -> ()>(f: F) with F::E { f() }
fn ru(f: fn()) { f() }
effect Op { fn hit(m: &Mutex<Tz>); fn own(); }
handler Hh for Op with Alloc, Lock { fn hit(m) { wz(m) } fn own() { } }
handler Ho(m: &Mutex<Tz>) for Op with Alloc, Lock { fn hit(m) { } fn own() { wz(self.m) } }
handler Hf(m: &Mutex<Tz>) for Op with Alloc, Lock { fn hit(m) { } fn own() { } finally { wz(self.m) } }
trait Tr { fn tr(&self) with Alloc, Lock; }
impl Tr for Mm { fn tr(&self) with Alloc, Lock { wz(&self.m) } }
fn gt<X: Tr>(x: &X) with Alloc, Lock { x.tr() }
struct Dr { m: &Mutex<Tz> } drop with Alloc, Lock { wz(self.m) }
struct Op2 { o: Option<Mutex<Tz>> }
trait Set { fn set(&mut self) with Alloc; }
impl Set for Tz { fn set(&mut self) with Alloc { let t = self; W } }
fn gs<X: Set>(m: &Mutex<X>) with Alloc, Lock { m.with_lock(|t| t.set()) }
fn gf<X>(m: &Mutex<X>, f: fn(&mut X)) with Lock { m.with_lock(f) }
fn gF<X, F: Fn(&mut X) -> ()>(m: &Mutex<X>, f: F) with Lock, F::E { m.with_lock(|t| f(t)) }
fn rh(h: &Hm) with Alloc, Lock { wz(h.m) }
fn sl(ms: &[Mutex<Tz>]) with Alloc, Lock requires 0usize < ms.len { ms[0].with_lock(|t| { W }) }
fn om(o: &Option<Mutex<Tz>>) with Alloc, Lock { match o { Some(m) => wz(m), None => () } }
fn pm(o: &Op2) with Alloc, Lock { om(&o.o) }
fn mb(m: &mut Mutex<Tz>) with Alloc, Lock { wz(&*m) }
fn ig<X>(x: &X) { }
fn hv(m: Mutex<Tz>) with Alloc, Lock { wz(&m) }
fn ab(m: &Mutex<Tz>) with Alloc, Lock, Fail<Int> { m.with_lock(|t| { { W }; fail(1) }) }
fn pick<X>(a: &X, b: &X) -> &{a, b} X { if true { a } else { b } }
fn sam<X>(a: &X) -> &X { a }
fn bx(b: &Box<Mutex<Tz>>) with Alloc, Lock { wz(&**b) }
"""
ROUTES = {
    'lock': ('let m = mutex(Tz { z: &mut w, n: 0 });',
        'm.with_lock(|t| { W })'),
    'lockcall': ('let m = mutex(Tz { z: &mut w, n: 0 });',
        'm.with_lock(|t| hz(t))'),
    'fn': ('let m = mutex(Tz { z: &mut w, n: 0 });',
        'wz(&m)'),
    'fn2': ('let m = mutex(Tz { z: &mut w, n: 0 });',
        'wz2(&m)'),
    'holder': ('let m = mutex(Tz { z: &mut w, n: 0 });',
        'wh(Hm { m: &m })'),
    'struct': ('let s = Mm { m: mutex(Tz { z: &mut w, n: 0 }), n: 0 };',
        'wm(&s)'),
    'structlock': ('let s = Mm { m: mutex(Tz { z: &mut w, n: 0 }), n: 0 };',
        's.m.with_lock(|t| { W })'),
    'unseen': ('let m = mutex(Tz { z: &mut w, n: 0 });',
        'ap(&m, |t| { W })'),
    'clos': ('let m = mutex(Tz { z: &mut w, n: 0 });',
        '{ let f = || wz(&m); f() }'),
    'run': ('let m = mutex(Tz { z: &mut w, n: 0 });',
        'run(|| wz(&m))'),
    'ru': ('let m = mutex(Tz { z: &mut w, n: 0 });',
        'ru(|| wz(&m))'),
    'runlock': ('let m = mutex(Tz { z: &mut w, n: 0 });',
        'run(|| m.with_lock(|t| { W }))'),
    'op': ('let m = mutex(Tz { z: &mut w, n: 0 });',
        'with Hh { hit(&m) }'),
    'state': ('let m = mutex(Tz { z: &mut w, n: 0 });',
        'with Ho(&m) { own() }'),
    'fin': ('let m = mutex(Tz { z: &mut w, n: 0 });',
        'with Hf(&m) { own() }'),
    'drop': ('let m = mutex(Tz { z: &mut w, n: 0 });',
        '{ let _d = Dr { m: &m }; }'),
    'rc': ('let m = rc(mutex(Tz { z: &mut w, n: 0 }));',
        'm.with_lock(|t| { W })'),
    'rcfn': ('let m = rc(mutex(Tz { z: &mut w, n: 0 }));',
        'wz(&*m)'),
    'rcclone': ('let m0 = rc(mutex(Tz { z: &mut w, n: 0 })); let m = rc_clone(&m0);',
        'm.with_lock(|t| { W })'),
    'arc': ('let m = arc(mutex(Tz { z: &mut w, n: 0 }));',
        'm.with_lock(|t| { W })'),
    'nested': ('let m = mutex(Tz { z: &mut w, n: 0 }); let o = mutex(&m);',
        'o.with_lock(|i| (**i).with_lock(|t| { W }))'),
    'inner': ('let m = mutex(Tz { z: &mut w, n: 0 }); let q = mutex(0);',
        'q.with_lock(|n| { *n = 1; m.with_lock(|t| { W }) })'),
    'if': ('let m = mutex(Tz { z: &mut w, n: 0 });',
        'if **w == 1 { m.with_lock(|t| { W }) }'),
    'loop': ('let m = mutex(Tz { z: &mut w, n: 0 });',
        'for _i in 0..2 { m.with_lock(|t| { W }) }'),
    'inside': ('let m = mutex(Tz { z: &mut w, n: 0 });',
        'let j = 0; m.with_lock(|t| { { W }; j = *p }); let p = &j'),
    'var': ('let m = mutex(Tz { z: &mut w, n: 0 });',
        'let f = |t: &mut Tz| { W }; m.with_lock(f)'),
    'inner2': ('let m = mutex(Tz { z: &mut w, n: 0 });',
        'm.with_lock(|t| { let g = || { W }; g() })'),
    'innerfn': ('let m = mutex(Tz { z: &mut w, n: 0 });',
        'm.with_lock(|t| { let g = |u: &mut Tz| hz(u); g(t) })'),
    'gs': ('let m = mutex(Tz { z: &mut w, n: 0 });',
        'gs(&m)'),
    'gf': ('let m = mutex(Tz { z: &mut w, n: 0 });',
        'gf(&m, |t| { W })'),
    'gfn': ('let m = mutex(Tz { z: &mut w, n: 0 });',
        'gf(&m, hz)'),
    'gF': ('let m = mutex(Tz { z: &mut w, n: 0 });',
        'gF(&m, |t| { W })'),
    'fnval': ('let m = mutex(Tz { z: &mut w, n: 0 });',
        'm.with_lock(hz)'),
    'method': ('let m = mutex(Tz { z: &mut w, n: 0 });',
        'm.with_lock(|t| t.set())'),
    'rh': ('let m = mutex(Tz { z: &mut w, n: 0 });',
        'rh(&Hm { m: &m })'),
    'rh2': ('let m = mutex(Tz { z: &mut w, n: 0 }); let h = Hm { m: &m };',
        'rh(&h)'),
    'arr': ('let a = [mutex(Tz { z: &mut w, n: 0 })];',
        'sl(&a)'),
    'arrlock': ('let a = [mutex(Tz { z: &mut w, n: 0 })];',
        'a[0].with_lock(|t| { W })'),
    'opt': ('let o = Some(mutex(Tz { z: &mut w, n: 0 }));',
        'om(&o)'),
    'opts': ('let o = Op2 { o: Some(mutex(Tz { z: &mut w, n: 0 })) };',
        'pm(&o)'),
    'mutref': ('let m = mutex(Tz { z: &mut w, n: 0 });',
        'mb(&mut m)'),
    'byval': ('let m = mutex(Tz { z: &mut w, n: 0 });',
        'hv(m)'),
    'box': ('let b = Box::new(mutex(Tz { z: &mut w, n: 0 }));',
        'bx(&b)'),
    'ref2': ('let m = mutex(Tz { z: &mut w, n: 0 }); let r = &m;',
        'wz(r)'),
    'refref': ('let m = mutex(Tz { z: &mut w, n: 0 }); let r = &m; let q = &r;',
        'wz(*q)'),
    'alias': ('let m = mutex(Tz { z: &mut w, n: 0 });',
        'm.with_lock(|t| { let q = &mut *t.z; **q = Box::new(9) })'),
    'match': ('let m = mutex(Tz { z: &mut w, n: 0 });',
        'm.with_lock(|t| { let Tz { z, n: _ } = t; ***z = Box::new(9) })'),
    'ret': ('let m = mutex(Tz { z: &mut w, n: 0 });',
        'let _z = m.with_lock(|t| { { W }; return 3; })'),
    'reborrow': ('let m = mutex(Tz { z: &mut w, n: 0 });',
        'm.with_lock(|t| { let u = &mut *t; hz(u) })'),
    'sam': ('let m = mutex(Tz { z: &mut w, n: 0 });',
        'sam(&m).with_lock(|t| { W })'),
    'pick': ('let m = mutex(Tz { z: &mut w, n: 0 }); let m2 = mutex(Tz { z: &mut w2, n: 0 });',
        'pick(&m2, &m).with_lock(|t| { W })'),
    'ig': ('let m = mutex(Tz { z: &mut w, n: 0 });',
        'ig(&m)'),
    'ign': ('let m = mutex(Tz { z: &mut w, n: 0 });',
        'm.with_lock(|t| { t.n = 3 })'),
}
# Each takes `Alloc`, which the functions around it declare.
DOES = {"write": "**t.z = Box::new(9)", "read": "let _k = Box::new(***t.z);", "beside": "t.n = *Box::new(3)"}


def used(main):
    """The items that `main` names, directly or through another."""
    items = ITEMS.splitlines()
    names = [re.search(r"(?:fn|struct|effect|handler|trait|impl) (\w+)", i)[1] for i in items]
    text, keep = main, set()
    while True:
        words = set(re.findall(r"\w+", text))
        new = {k for k, n in enumerate(names) if k not in keep and n in words}
        # An op is named without its effect, a method without its trait.
        new |= {k for k, i in enumerate(items) if k not in keep and i.startswith(("effect", "trait"))
                and words & set(re.findall(r"fn (\w+)", i))}
        if not new:
            return "".join(items[k] + "\n" for k in sorted(keep))
        keep |= new
        text += "\n".join(items[k] for k in new)


def programs():
    for route, (make, go) in ROUTES.items():
        for does, code in DOES.items():
            for end, read in (("use", "*p"), ("over", "0")):
                other = "let x2 = Box::new(1); let w2 = &mut x2; " if "w2" in make else ""
                lock = "" if route == "ig" else ", Lock"
                main = (f"fn main() -> Int with Alloc, Free{lock} {{ let x = Box::new(1); let w = &mut x; "
                        f"{other}{make} let p = &**w; {go}; {read} }}\n")
                text = re.sub(r"\bW\b", lambda _: code, used(main) + main)
                yield f"lock-writes-{route}-{does}-{end}.weir", text


def main():
    if len(sys.argv) != 3 or sys.argv[1] != "--emit":
        sys.exit(__doc__)
    os.makedirs(sys.argv[2], exist_ok=True)
    for name, text in programs():
        with open(os.path.join(sys.argv[2], name), "w") as f:
            f.write(text)


main()
