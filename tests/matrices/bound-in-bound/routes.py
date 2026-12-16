#!/usr/bin/env python3
"""Hole B of round r10817 (decision 10901; docs/agent/rules.md 42): a function `within outer`
hands one of its capability parameters to a stricter extent, and its caller supplies a capability
whose clause row `outer` admits and the stricter extent does not. The parameter's row, declared or
inferred narrower than `outer` and published, is what its calls compare (R-BoundSupply clause 7).

Subject rules: R-Bound R-BoundSupply R-Envelope R-Owner R-Residual

A program = cap x form x use x extent (row `{cap}-{form}-{use}-{extent}`).
  cap:    root (`main` supplies the root `Alloc`, row {heap, block, halt}; outer admits heap,
          inner `{halt, diverge}` does not), poke (a user `Alloc` over the root whose clauses
          call a row-less extern: outer admits `foreign`, inner does not), fixed (the control: a
          bump allocator over a buffer, clause row {}: every extent admits it).
  form:   infer (no declared row), declared (`row {...}` written within the inner limit), chain
          (`mk2 within outer` hands it on to `mk within outer`), closure (`mk` hands a closure that
          captures it to an unlimited runner, the extent inside the closure), lend (a handler
          over it whose clause runs the extent, its instance handed to `mk[g: Gl] within outer`).
  use:    direct (`new[a]`/`destroy[a]` in the extent), arena (an arena over it, made and
          allocated through in the extent), inst (a handler `Hk[up: Alloc]` over it installed
          in the extent, its clause allocating through `up`).
  extent: within, fn (a callee `within inner`), env (a callback `fn() within inner` of an unlimited
          callee), clause (the code in a clause of an
          instance handed to a callee `within inner`), withcl (its `with` inside a `within inner`),
          finally (the code in a `finally`, its `with` inside the block), dyn (a `dyn` box
          capturing it, called inside `within inner`). The same-thread children (`childin`, a
          `within inner` in a `spawn_local` child; `childout`, one spawned inside it and started
          at its suspension) are retired with deferral (decision 13272).

usage: routes.py --emit DIR (writes `DIR/bound-in-bound-<row>.w`). The driver of round r10817's
hunt, spikes/r10817-boundsupplyfix/bib.py, writes the same programs.
"""
import itertools, os, sys

HEAD = '''extern "C" fn poke(a: Int) -> Int { a }
struct Q: forget copy { x: Int }
effect Ky { linear op y() -> Unit; }
handler KyH for Ky { linear y() cont k { resume k(()) } }
effect Kc { tail op go() -> Unit; }
effect Kq { tail op go() -> Unit; }
effect Gl { tail op get() -> Unit; }
'''
BK = 'handler Bk[up: Alloc] for Alloc region up { tail alloc(l: Layout) { poke(1); up.alloc(l) } tail free(m: Mem[_]) { poke(1); up.free(m) } tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) } }'
UA = 'handler Ua(mut buf: &mut Slice u8, mut used: usize) for Alloc { tail alloc(l: Layout) { unsafe { mem_from_ptr(bump_alloc(bytes_storage(&mut *self.buf), &mut self.used, &l), l.size) } } tail free(p: Mem[_]) { discard p } tail resize(p: &mut Mem[_], l: Layout) { () } }'
NAMES = 'Alloc, Free, Lock, Panic, Process, Ky, Kc, Kq, Gl'
BOUNDS = {
    # cap: (outer, inner, declared row within inner)
    'root': (f'names only {{{NAMES}}} ground {{heap, block, halt, diverge}}', f'names only {{{NAMES}}} ground {{halt, diverge}}', 'halt'),
    'poke': (f'names only {{{NAMES}}} ground {{heap, block, halt, diverge, foreign}}', f'names only {{{NAMES}}} ground {{heap, block, halt, diverge}}', 'heap, block, halt'),
    'fixed': (f'names only {{{NAMES}}} ground {{heap, block, halt, diverge}}', f'names only {{{NAMES}}} ground {{halt, diverge}}', 'halt'),
}
USES = {
    'direct': lambda a: f'let b = new[{a}] Q {{ x: 1 }}; destroy[{a}] b',
    'arena': lambda a: f'let s = arena[{a}](); let y = alloc_ref(s, Q {{ x: 1 }}); destroy s',
    'inst': lambda a: f'with hk = Hk[{a}] {{ hk.go() }}',
}
HK = 'handler Hk[up: Alloc] for Kq { tail go() { let b = new[up] Q { x: 1 }; destroy[up] b } }'
EXTENTS = ['within', 'fn', 'env', 'clause', 'withcl', 'finally', 'dyn']


def extent(kind, a, body, items):
    """The code of `mk` running `body` (which uses capability `a`) in extent `kind`."""
    if kind == 'within':
        return f'within inner {{ {body} }}'
    if kind == 'fn':
        items.append(f'fn rt[c: Alloc]() -> Unit within inner {{ {body.replace(f"[{a}]", "[c]")} }}')
        return f'rt[{a}]()'
    if kind == 'env':
        items.append('fn run(f: fn() -> Unit within inner) -> Unit { f() }')
        return f'run(|| -> Unit {{ {body} }})'
    if kind in ('clause', 'withcl'):
        items.append(f'handler Hc[c: Alloc] for Kc {{ tail go() {{ {body.replace(f"[{a}]", "[c]")} }} }}')
        if kind == 'clause':
            items.append('fn rtc[kc: Kc]() -> Unit within inner { kc.go() }')
            return f'with kc = Hc[{a}] {{ rtc[kc]() }}'
        return f'within inner {{ with kc = Hc[{a}] {{ kc.go() }} }}'
    if kind == 'finally':
        items.append(f'handler Hf[c: Alloc] for Kc {{ tail go() {{ () }} finally {{ {body.replace(f"[{a}]", "[c]")} }} }}')
        return f'within inner {{ with kc = Hf[{a}] {{ kc.go() }} }}'
    if kind == 'dyn':
        return f'let d = dyn[{a}] fn[cd: Alloc] || -> Unit {{ {body.replace(f"[{a}]", "[cd]")} }}; within inner {{ d[{a}]() }}; destroy d'
    raise KeyError(kind)


def program(cap, form, use, ext):
    outer, inner, row = BOUNDS[cap]
    items = []
    if use == 'inst':
        items.append(HK)
    body = USES[use]('a')
    code = extent(ext, 'a', body, items)
    decl = f'a: Alloc row {{{row}}}' if form == 'declared' else 'a: Alloc'
    if form == 'closure':
        items.append('fn go(f: fn() -> Unit) -> Unit { f() }')
        items.append(f'fn mk[{decl}]() -> Unit within outer {{ go(|| -> Unit {{ {code} }}) }}')
    elif form == 'lend':
        # `mk` is handed the capability as a handler's Δ_inst through an op it performs: the
        # `Gl` instance over `a` runs the extent in its clause, `mk` bounded by `outer`.
        items.append(f'handler Hl[a: Alloc] for Gl {{ tail get() {{ {code} }} }}')
        items.append('fn mk[g: Gl]() -> Unit within outer { g.get() }')
    else:
        items.append(f'fn mk[{decl}]() -> Unit within outer {{ {code} }}')
    if form == 'chain':
        items.append('fn mk2[a: Alloc]() -> Unit within outer { mk[a]() }')
    callee = 'mk2' if form == 'chain' else 'mk'
    if cap == 'root':
        sup, wrap = 'al', lambda s: s
    elif cap == 'poke':
        items.insert(0, BK)
        sup, wrap = 'bk', lambda s: f'with bk = Bk[al] {{ {s} }}'
    else:
        items.insert(0, UA)
        sup, wrap = 'ub2', lambda s: f'let ub = array_repeat(0u8, 65536); with ub2 = Ua(array_view_mut(&mut ub), 0usize) {{ {s} }}'
    call = f'with g = Hl[{sup}] {{ mk[g]() }}' if form == 'lend' else f'{callee}[{sup}]()'
    decl = '[al: Alloc]' if 'al]' in wrap(call) or '[al]' in call else ''
    main = f'fn main{decl}() -> Int {{ {wrap(call)}; 1 }}'
    bounds = f'limit outer = {outer};\nlimit inner = {inner};'
    pre = 'use std::alloc::{bump_alloc};\n' if cap == 'fixed' else ''
    return pre + HEAD + bounds + '\n' + '\n'.join(items) + '\n' + main + '\n'


def family():
    for cap, form, use, ext in itertools.product(BOUNDS, ['infer', 'declared', 'chain', 'closure', 'lend'], USES, EXTENTS):
        yield f'{cap}-{form}-{use}-{ext}.w', program(cap, form, use, ext)



def main():
    if len(sys.argv) != 3 or sys.argv[1] != "--emit":
        sys.exit("usage: routes.py --emit DIR")
    os.makedirs(sys.argv[2], exist_ok=True)
    for n, s in family():
        with open(os.path.join(sys.argv[2], f"bound-in-bound-{n}"), "w") as fh:
            fh.write(s)


if __name__ == "__main__":
    main()
