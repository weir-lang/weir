#!/usr/bin/env python3
"""Decision 6930's adversarial hunt (docs/agent/rules.md rule 42), R-HandOut clause 7's clause
side: an unlent trait-op clause value (`Iterator::next`) may hand out what the receiver's referent holds
through shared borrows.

One program per row (surface `.weir`; Core W `.w` where surface cannot say it). The matrix is source
kind x item kind x what happens to the source while the item is held x where the item goes (see SOURCES,
ITEMS, OPS, SITES; row `{src}-{item}-{op}-{site}`); the x-* rows are adversarial routes past it
(xroutes.py); the `std-*` and `sr-*` rows are over std's own `xs.iter()` cursors taken to yield `&T`
(stdroutes.py). Rows that cannot be spelled are not emitted.

Subject rules: R-Dyn R-EntryFact R-Escape R-HandOut R-Held R-Loan R-ShapeStable R-Spawn R-Store W-ClosureBorrow W-Type

usage: routes.py --emit DIR (writes `DIR/handout-<row>.weir` or `.w`); `just matrices handout` checks every program
and runs the monitors over the accepted ones (scripts/matrices.py, tests/matrices/list.txt). Results history:
`spikes/handout-clause7/`.
"""
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import stdroutes  # noqa: E402
import xroutes  # noqa: E402

# ---------------------------------------------------------------------------------------------------
# Source kinds: what the cursor iterates.  Each is a dict:
#   uses     `use` lines
#   setup    statements of `main` that make the source (`xs`, or `r` for the handles)
#   field    the cursor field's type, by mutability (T: the element parameter)
#   gen      the cursor's generic parameter list (`<T>`, `<V>`, or '')
#   borrow   how `main` hands the source to the cursor, by mutability
#   pty      the type `first` (the `ret` site) takes the source as, by mutability
#   body     the `next` body for an item kind (None: not expressible, with the reason in `na`)
#   elem     the element type at the instance (`Int` or `u8`)
#   ops      what is done to the source while the item is held (None: n/a, reason in `opna`)
# ---------------------------------------------------------------------------------------------------

ITEMS = ['ref', 'mut', 'cpy', 'own', 'view']
ITEM_DOC = {'ref': '`&T`', 'mut': '`&mut T` (the cursor holds `&mut`, 4412)', 'cpy': 'a copy',
            'own': 'an owned value (`Box<T>`)', 'view': 'a view `&[T]`'}


def item_ty(item, t):
    return {'ref': f'&{t}', 'mut': f'&mut {t}', 'cpy': t, 'own': f'Box<{t}>', 'view': f'&[{t}]'}[item]


def idx_body(ln, el, pre=''):
    """`next` over an indexed source: `el(i)` is the item expression at index `i`."""
    return (f'{pre}let i = self.i;\n        if i < {ln} {{\n            self.i = i +% 1;\n'
            f'            Some({el})\n        }} else {{\n            None\n        }}')


def indexed(item, ln):
    el = {'ref': '&self.b[i]', 'mut': '&mut self.b[i]', 'cpy': 'self.b[i]', 'own': 'Box::new(self.b[i])',
          'view': '&self.b[i..]'}[item]
    return idx_body(ln, el)


def got(item, call, getm):
    """`next` over a source with a lookup `get` returning `Option<&T>` (`getm`: its `&mut` form)."""
    if item == 'ref':
        return call
    if item == 'mut':
        return getm
    if item == 'cpy':
        return f'match {call} {{\n            Some(r) => Some(*r),\n            None => None,\n        }}'
    if item == 'own':
        return f'match {call} {{\n            Some(r) => Some(Box::new(*r)),\n            None => None,\n        }}'
    return None


BUF_SETUP = ['let xs: Buf<Int> = Buf::new();', 'xs.push(3);', 'xs.push(4);']
ARR_SETUP = ['let xs: [Int; 4] = [3, 4, 5, 6];']
LOOP40 = lambda s: f'let j = 0;\nwhile j < 40 {{\n    {s}\n    j = j +% 1;\n}};'

SOURCES = {
    'buf': dict(
        doc='`Buf<T>`', uses=['use std::buf::{Buf};'], setup=BUF_SETUP, gen='<T>',
        field=lambda m: f'&{m}Buf<T>', borrow=lambda m: f'&{m}xs', pty=lambda m: f'&{m}Buf<Int>',
        body=lambda item: indexed(item, 'self.b.len'), elem='Int',
        ops=dict(wo='if 0 < xs.len { xs[0] = 9 };',
                 wb='let m = &mut xs;\nif 0 < m.len { m[0] = 9 };',
                 wf='wr(&mut xs);', push=LOOP40('xs.push(5);'), dstr='destroy xs;', mv='let ys = xs;'),
        helpers=['fn wr(b: &mut Buf<Int>) {\n    if 0 < b.len { b[0] = 9 }\n}'],
        moved='xs'),
    'slb': dict(
        doc='a slice `&[T]` of a `Buf<T>`', uses=['use std::buf::{Buf};'], setup=BUF_SETUP, gen='<T>',
        field=lambda m: f'&{m}[T]', borrow=lambda m: f'&{m}xs[..]', pty=lambda m: f'&{m}[Int]',
        body=lambda item: indexed(item, 'self.b.len()'), elem='Int',
        ops=dict(wo='if 0 < xs.len { xs[0] = 9 };',
                 wb='let m = &mut xs;\nif 0 < m.len { m[0] = 9 };',
                 wf='wr(&mut xs);', push=LOOP40('xs.push(5);'), dstr='destroy xs;', mv='let ys = xs;'),
        helpers=['fn wr(b: &mut Buf<Int>) {\n    if 0 < b.len { b[0] = 9 }\n}'],
        moved='xs'),
    'sla': dict(
        doc='a slice `&[T]` of an array', uses=[], setup=ARR_SETUP, gen='<T>',
        field=lambda m: f'&{m}[T]', borrow=lambda m: f'&{m}xs[..]', pty=lambda m: f'&{m}[Int]',
        body=lambda item: indexed(item, 'self.b.len()'), elem='Int',
        ops=dict(wo='xs[0] = 9;', wb='let m = &mut xs;\nm[0] = 9;', wf='wr(&mut xs);',
                 dstr='destroy xs;', mv='let ys = xs;'),
        opna=dict(push='an array does not grow'), alloc=False,
        helpers=['fn wr(b: &mut [Int; 4]) {\n    b[0] = 9\n}'], moved='xs'),
    'arr': dict(
        doc='an array `[T; 4]`', uses=[], setup=ARR_SETUP, gen='<T>',
        field=lambda m: f'&{m}[T; 4]', borrow=lambda m: f'&{m}xs', pty=lambda m: f'&{m}[Int; 4]',
        body=lambda item: indexed(item, 'self.b.len()'), elem='Int',
        ops=dict(wo='xs[0] = 9;', wb='let m = &mut xs;\nm[0] = 9;', wf='wr(&mut xs);',
                 dstr='destroy xs;', mv='let ys = xs;'),
        opna=dict(push='an array does not grow'), alloc=False,
        helpers=['fn wr(b: &mut [Int; 4]) {\n    b[0] = 9\n}'], moved='xs'),
    'deq': dict(
        doc='`Deque<T>`', uses=['use std::deque::{Deque};'], gen='<T>',
        setup=['let xs: Deque<Int> = Deque::new();', 'xs.push_back(3);', 'xs.push_back(4);'],
        field=lambda m: f'&{m}Deque<T>', borrow=lambda m: f'&{m}xs', pty=lambda m: f'&{m}Deque<Int>',
        body=lambda item: None if item == 'view' else
        'let i = self.i;\n        self.i = i +% 1;\n        ' + got(item, 'self.b.get(i)', 'self.b.get_mut(i)'),
        na=dict(view='a `Deque` has no contiguous view'), elem='Int',
        ops=dict(wo='if let Some(e) = xs.get_mut(0) { *e = 9 };',
                 wb='let m = &mut xs;\nif let Some(e) = m.get_mut(0) { *e = 9 };',
                 wf='wr(&mut xs);', push=LOOP40('xs.push_back(5);'), dstr='destroy xs;', mv='let ys = xs;'),
        helpers=['fn wr(b: &mut Deque<Int>) {\n    if let Some(e) = b.get_mut(0) { *e = 9 }\n}'],
        moved='xs'),
    'map': dict(
        doc='`HashMap<K, V>`', uses=['use std::map::{HashMap};'], gen='<V>', ix='Int',
        setup=['let xs: HashMap<Int, Int> = HashMap::new();', 'let _ = xs.insert(0, 3);',
               'let _ = xs.insert(1, 4);'],
        field=lambda m: f'&{m}HashMap<Int, V>', borrow=lambda m: f'&{m}xs',
        pty=lambda m: f'&{m}HashMap<Int, Int>',
        body=lambda item: None if item == 'view' else
        'let k = self.i;\n        self.i = k +% 1;\n        ' + got(item, 'self.b.get(&k)', 'self.b.get_mut(&k)'),
        na=dict(view='a `HashMap` has no contiguous view'), elem='Int',
        ops=dict(wo='if let Some(e) = xs.get_mut(&0) { *e = 9 };',
                 wb='let m = &mut xs;\nif let Some(e) = m.get_mut(&0) { *e = 9 };',
                 wf='wr(&mut xs);', push=LOOP40('let _ = xs.insert(j +% 2, 5);'), dstr='destroy xs;',
                 mv='let ys = xs;'),
        helpers=['fn wr(b: &mut HashMap<Int, Int>) {\n    if let Some(e) = b.get_mut(&0) { *e = 9 }\n}'],
        moved='xs'),
    'str': dict(
        doc='`String` bytes', uses=['use std::string::{String};'], gen='',
        setup=['let xs = String::from_str("abcd");'],
        field=lambda m: f'&{m}String', borrow=lambda m: f'&{m}xs', pty=lambda m: f'&{m}String',
        body=lambda item: None if item in ('mut', 'ref') else idx_body('v.len()', {
            'cpy': 'v[i]', 'own': 'Box::new(v[i])', 'view': '&v[i..]'}[item],
            pre='let v = self.b.as_bytes();\n        '),
        na=dict(mut='a `String` lends no `&mut` to its bytes',
                ref='no `&u8` borrows one byte of a `Bytes` (S-Type): the `view` rows lend the bytes'),
        elem='u8',
        ops=dict(wo='xs.make_ascii_uppercase();', wb='let m = &mut xs;\nm.make_ascii_uppercase();',
                 wf='wr(&mut xs);', push=LOOP40('xs.push_str("zzzzzzzz");'), dstr='destroy xs;',
                 mv='let ys = xs;'),
        helpers=['fn wr(b: &mut String) {\n    b.make_ascii_uppercase()\n}'], moved='xs'),
    'rc': dict(
        doc='a `Buf<T>` behind `Rc`', uses=['use std::buf::{Buf};'], gen='<T>',
        setup=BUF_SETUP[:1] + ['xs.push(3);', 'xs.push(4);', 'let r = rc(xs);'],
        field=lambda m: f'&{m}Buf<T>', borrow=lambda m: f'&{m}*r', pty=lambda m: f'&{m}Buf<Int>',
        body=lambda item: None if item == 'mut' else indexed(item, 'self.b.len'),
        na=dict(mut='an `Rc` payload is read-only (W-Type)'), elem='Int',
        ops=dict(wh='let r2 = rc_clone(&r);\ndestroy r;', dstr='destroy r;', mv='let r3 = r;'),
        opna=dict(wo='an `Rc` payload is read-only', wb='an `Rc` payload is read-only',
                  wf='an `Rc` payload is read-only', push='an `Rc` payload is read-only'),
        moved='r'),
    'ref': dict(
        doc='an array behind an arena `Ref`', uses=[], gen='<T>',
        setup=['let a = arena();', 'let r = alloc_ref(a, [3, 4, 5, 6]);'],
        field=lambda m: f'&{m}[T; 4]', borrow=lambda m: f'&{m}*r', pty=lambda m: f'&{m}[Int; 4]',
        body=lambda item: indexed(item, 'self.b.len()'), elem='Int',
        ops=dict(wo='(*r)[0] = 9;', wb='let m = &mut *r;\nm[0] = 9;', wf='wr(&mut *r);',
                 wh='let r2 = r;\n(*r2)[0] = 9;', dstr='destroy a;', mv='let r3 = r;'),
        opna=dict(push='an array does not grow'),
        helpers=['fn wr(b: &mut [Int; 4]) {\n    b[0] = 9\n}'], moved='a'),
}

OPS = ['wo', 'wb', 'wf', 'wh', 'push', 'dstr', 'mv', 'nxt', 'none']
OP_DOC = {'wo': 'a write through the owner', 'wb': 'a write through another `&mut` borrow',
          'wf': 'a write through a call taking `&mut`', 'wh': 'through a handle (Rc/Ref copy)',
          'push': 'a `push` that reallocates (40 times)', 'dstr': 'a `destroy`', 'mv': 'a move of the source',
          'nxt': "the cursor's next `next`", 'none': 'nothing'}
HAZARD = {'wo', 'wb', 'wf', 'wh', 'push', 'dstr', 'mv'}

# The `Spawn` stack's reading sites: `spr` and `spw` (a `spawn_local` child reading the item while
# the parent acts, or acting before the parent reads) are retired with same-thread children
# (decision 13272); `spn`, the cross-thread reader, is written as a `NurseryOn` child and emitted
# as a task of a surface-local `TExec` (`task_port`).
SITES = ['loc', 'ret', 'fld', 'clo', 'spn']
SITE_DOC = {'loc': 'a local', 'ret': 'a value a fn returns', 'fld': 'a struct field',
            'clo': 'a closure capture', 'spn': 'a task reading it beside the body'}


# A spawned reader's site: (out local, nursery, op, the reader's store of the read, the result)
OUT = {'spn': ('let out = atomic(0);', 'NurseryOn', 'spawn', lambda u: f'out.store({u}, SeqCst)', 'out.load(SeqCst)')}

# The task form of `spn` and `x-spawn-ws-*` (decision 13274; the review of PortGen's
# `port_spn.py`): the corpus ports' minimal executor in surface syntax, `n.yield_now()` after the
# spawn so the hazard runs beside the task (guarded where it consumes, since `yield_now` is
# `once`; none for an exclusive handler-state source, whose body would migrate under it, R-Migrate).
# The built-ins TEXEC calls, declared in std::sched since the built-ins moved to their home modules.
SCHED_USE = 'use std::sched::{slot_done, slot_drop, slot_next, slot_push_ready, slot_take, task};'
TEXEC = '''
effect Tasks {
    once fn yield_now();
    fn spawn(f: held fn());
}

handler TExec(s: Slots<Unit, once>): shared strict cross for Tasks with th: Threads {
    once fn yield_now() cont k {
        slot_push_ready(self.s, k)
    }
    fn spawn(f: fn()) {
        slot_push_ready(self.s, task(f))
    }
    finally {
        par[th] i in 0..2 {
            loop {
                if slot_next(self.s) {
                    let k = slot_take(self.s);
                    resume k(());
                    slot_done(self.s)
                } else {
                    break
                }
            }
        };
        slot_drop(self.s)
    }
}
'''


def task_port(row, t):
    """Row `row`'s `NurseryOn` reader rewritten as a task of `TExec`."""
    t = t.replace('fn main() -> Int with Alloc {', 'fn main() -> Int with Alloc, Threads {')
    t = t.replace('with n = NurseryOn {', 'with n = TExec(slots()) {')
    t = t.replace('with WorkStealing {', '{')
    if not re.match(r'hs[bo]-', row):
        t = re.sub(r'(\n(\s*)n\.spawn\(.*\);\n)', lambda m: m.group(1) + m.group(2) + 'n.yield_now();\n', t, count=1)
        if re.search(r'-(dstr|mv)-spn\.weir$', row):
            m = re.search(r'\n(\s*)n\.yield_now\(\);\n((?:.*\n)*?)\s*\};\n', t)
            v = re.findall(r'(?:destroy|let \w+ =|move\()\s*(\w+)', m.group(2))
            if v:
                t = t.replace(m.group(1) + 'n.yield_now();\n',
                              m.group(1) + 'n.yield_now() on_abort { destroy %s };\n' % v[0], 1)
    lines = t.split('\n')
    k = 0
    while k < len(lines) and lines[k].startswith('use '):
        k += 1
    return '\n'.join(lines[:k] + [SCHED_USE]) + '\n' + TEXEC + '\n'.join(lines[k:])


def use(item, e, elem):
    cv = (lambda x: f'Int::from({x})') if elem == 'u8' else (lambda x: x)
    if item in ('ref', 'mut'):
        return f'match {e} {{ Some(r) => {cv("*r")}, None => 0 }}'
    if item == 'cpy':
        return f'match {e} {{ Some(v) => {cv("v")}, None => 0 }}'
    if item == 'own':
        return f'match &{e} {{ Some(v) => {cv("**v")}, None => 0 }}'
    return f'match {e} {{ Some(v) => if 0 < v.len() {{ {cv("v[0]")} }} else {{ 0 }}, None => 0 }}'


def cursor(src, item):
    """The cursor struct and its `Iterator` impl, or None with the reason."""
    s = SOURCES[src]
    body = s['body'](item)
    if body is None:
        return None
    m = 'mut ' if item == 'mut' else ''
    gen = s['gen']
    tp = gen[1:-1] if gen else s['elem']
    bound = f'<{tp}: copy>' if gen and item in ('cpy', 'own') else gen
    ix = s.get('ix', 'usize')
    row = ' with Alloc' if item == 'own' else ''
    return (f'struct Cur{gen}: forget {{\n    b: {s["field"](m)},\n'
            f'    i: {ix},\n}}\n\nimpl{bound} Iterator for Cur{gen} {{\n    type Item = {item_ty(item, tp)};\n\n'
            f'    fn next(&mut self) -> Option<{item_ty(item, tp)}>{row} {{\n        {body}\n    }}\n}}')


def indent(stmts, n=4):
    out = []
    for st in stmts:
        if not st:
            continue
        for line in st.split('\n'):
            out.append(' ' * n + line if line else '')
    return out


def program(src, item, op, site):
    """The program of one matrix row, or (None, reason)."""
    s = SOURCES[src]
    if s['body'](item) is None:
        return None, s['na'][item]
    if op in s.get('opna', {}):
        return None, s['opna'][op]
    if op not in ('nxt', 'none') and op not in s['ops']:
        return None, f'{OP_DOC[op]} does not apply to {s["doc"]}'
    m = 'mut ' if item == 'mut' else ''
    elem = s['elem']
    ity = item_ty(item, elem)
    ix0 = '0'
    items = list(s['uses']) + ['use std::iter::{Iterator};', '', cursor(src, item)]
    if op in ('wf',):
        items += s['helpers']
    opst = {'nxt': 'let y = it.next();', 'none': ''}[op] if op in ('nxt', 'none') else s['ops'][op]
    body = list(s['setup'])
    mk = f'Cur {{ b: {s["borrow"](m)}, i: {ix0} }}'
    U = lambda e: use(item, e, elem)
    if site == 'ret':
        row = ' with Alloc' if item == 'own' else ''
        pull2 = '\n    let y = it.next();' if op == 'nxt' else ''
        items.append(f'fn first(s: {s["pty"](m)}) -> Option<{ity}>{row} {{\n    let it = Cur {{ b: s, i: {ix0} }};\n'
                     f'    let x = it.next();{pull2}\n    x\n}}')
        body += [f'let x = first({s["borrow"](m)});']
        if op != 'nxt':
            body.append(opst)
        body.append(U('x'))
    elif site in ('loc', 'fld', 'clo'):
        body += [f'let it = {mk};', 'let x = it.next();']
        if site == 'fld':
            items.append('struct Hold<X> {\n    x: X,\n}')
            body += ['let h = Hold { x };', opst, 'let Hold { x: y } = h;', U('y')]
        elif site == 'clo':
            body += [f'let k = || {U("x")};', opst, 'k()']
        else:
            body += [opst, U('x')]
    elif site == 'spn':
        body += [f'let it = {mk};', 'let x = it.next();', OUT[site][0],
                 f'with n = {OUT[site][1]} {{\n    n.{OUT[site][2]}(|| {{ {OUT[site][3](U("x"))} }});\n'
                 + '\n'.join(indent([opst])) + '\n};', OUT[site][4]]
    else:
        raise KeyError(site)
    body = [b for b in body if b != '']
    alloc = s.get('alloc', True) or item == 'own' or site == 'spn'
    main = f'fn main() -> Int{" with Alloc" if alloc else ""} {{\n' + '\n'.join(indent(body)) + '\n}'
    return '\n'.join(items) + '\n\n' + main + '\n', None


# ---------------------------------------------------------------------------------------------------
# Handler-state sources: the item comes from a lending op of a user handler the cursor's `next`
# performs (`hso`: the state owns the array; `hsb`: the state borrows it).
# ---------------------------------------------------------------------------------------------------

def hs_effect(src, item):
    """The lending effect `Src` and its handler `H`, with the ops the row's item and ops need."""
    ops = ['    fn get(i: usize) -> &Int;']
    cl = ['    fn get(i) {\n        &self.%s[0]\n    }' % ('xs' if src == 'hso' else 'b')]
    if item == 'mut':
        ops.append('    fn get_mut(i: usize) -> &mut Int;')
        cl.append('    fn get_mut(i) {\n        &mut self.xs[0]\n    }')
    if item == 'view':
        ops.append('    fn view(i: usize) -> &[Int; 4];')
        cl.append('    fn view(i) {\n        %s\n    }' % ('&self.xs' if src == 'hso' else 'self.b'))
    if src == 'hso':
        ops += ['    fn get_mut0() -> &mut Int;', '    fn set(i: usize, v: Int);']
        cl += ['    fn get_mut0() {\n        &mut self.xs[0]\n    }', '    fn set(i, v) {\n        self.xs[0] = v\n    }']
    st = 'mut xs: [Int; 4]' if src == 'hso' else 'b: &[Int; 4]'
    return ('effect Src {\n' + '\n'.join(ops) + '\n}\n\nhandler H(' + st + ') for Src {\n'
            + '\n\n'.join(cl) + '\n}')


HS_EFFECT = ['hso', 'hsb']
HS_OPS = {
    'hso': dict(wo='set(0, 9);', wb='let m = get_mut0();\n*m = 9;', dstr='', nxt='let y = it.next();', none=''),
    'hsb': dict(wo='xs[0] = 9;', wb='let m = &mut xs;\nm[0] = 9;', wf='wr(&mut xs);', mv='let ys = xs;',
                dstr='xs[0] = 9;', nxt='let y = it.next();', none=''),
}
HS_DOC = {'hso': 'a user handler whose state owns the array', 'hsb': 'a user handler whose state borrows the array'}


def hs_program(src, item, op, site):
    if src == 'hsb' and item == 'mut':
        return None, 'the state holds a shared borrow: no `&mut` to lend'
    if op not in HS_OPS[src]:
        return None, f'{OP_DOC[op]} does not apply to {HS_DOC[src]}'
    if op == 'dstr' and site in ('spw',):
        return None, 'the `with` ends outside any child'
    el = {'ref': 'get(i)', 'mut': 'get_mut(i)', 'cpy': '*get(i)', 'own': 'Box::new(*get(i))', 'view': 'view(i)'}[item]
    pre = ''
    if item in ('cpy', 'own'):
        pre = 'let r = get(i);\n            '
        el = {'cpy': '*r', 'own': 'Box::new(*r)'}[item]
    ity = '&[Int; 4]' if item == 'view' else item_ty(item, 'Int')
    row = 'Src, Alloc' if item == 'own' else 'Src'
    items = ['use std::iter::{Iterator};', '', hs_effect(src, item), '',
             'struct HC: forget {\n    i: usize,\n}', '',
             f'impl Iterator for HC {{\n    type Item = {ity};\n\n    fn next(&mut self) -> Option<{ity}> with {row} {{\n'
             f'        let i = self.i;\n        if i < 2 {{\n            self.i = i +% 1;\n            {pre}Some({el})\n'
             f'        }} else {{\n            None\n        }}\n    }}\n}}', '']
    if op == 'wf':
        items.append('fn wr(b: &mut [Int; 4]) {\n    b[0] = 9\n}')
    U = lambda e: use(item, e, 'Int')
    inst = 'H([3, 4, 5, 6])' if src == 'hso' else 'H(&xs)'
    pre_main = [] if src == 'hso' else ['let xs: [Int; 4] = [3, 4, 5, 6];']
    opst = HS_OPS[src][op]
    # `dstr`: the item leaves the `with` (hso: the state ends; hsb: the source is written after it)
    after = op == 'dstr'
    inner, outer = [], []
    if site == 'ret':
        items.append(f'fn first() -> Option<{ity}> with {row} {{\n    let it = HC {{ i: 0 }};\n'
                     f'    let x = it.next();' + ('\n    let y = it.next();' if op == 'nxt' else '') + '\n    x\n}')
        inner = ['first()']
        if after:
            outer = ['let x = with ' + inst + ' {\n    first()\n};', opst, U('x')]
        else:
            inner = ['let x = first();', opst if op != 'nxt' else '', U('x')]
    elif site in ('loc', 'fld', 'clo'):
        hold, use_ = 'x', U('x')
        pre_i = ['let it = HC { i: 0 };', 'let x = it.next();']
        if site == 'fld':
            items.append('struct Hold<X> {\n    x: X,\n}')
            hold, use_ = 'Hold { x }', 'let Hold { x: y } = h;\n' + U('y')
        if site == 'clo':
            hold, use_ = f'|| {U("x")}', 'k()'
        name = {'loc': 'x', 'fld': 'h', 'clo': 'k'}[site]
        if after:
            outer = [f'let {name} = with {inst} {{\n' + '\n'.join(indent(pre_i + [hold])) + '\n};', opst, use_]
        else:
            inner = pre_i + ([] if site == 'loc' else [f'let {name} = {hold};']) + [opst, use_]
    elif site == 'spn':
        o = OUT[site]
        child = f'n.{o[2]}(|| {{ {o[3](U("x"))} }});'
        if after:
            # the task is spawned inside the `with` and may run after it ends
            outer = [o[0], f'with n = {o[1]} {{\n    with {inst} {{\n        let it = HC {{ i: 0 }};\n'
                     f'        let x = it.next();\n        {child}\n    }};\n' + '\n'.join(indent([opst])) + '\n};', o[4]]
        else:
            inner = ['let it = HC { i: 0 };', 'let x = it.next();', o[0],
                     f'with n = {o[1]} {{\n    {child}\n' + '\n'.join(indent([opst])) + '\n};', o[4]]
    if after:
        body = pre_main + outer
    else:
        body = pre_main + [f'with {inst} {{\n' + '\n'.join(indent([b for b in inner if b])) + '\n}']
    body = [b for b in body if b]
    alloc = item == 'own' or site == 'spn'
    main = f'fn main() -> Int{" with Alloc" if alloc else ""} {{\n' + '\n'.join(indent(body)) + '\n}'
    return '\n'.join(items) + '\n\n' + main + '\n', None


# ---------------------------------------------------------------------------------------------------
# std's own cursors, once `iter()` yields `&T` (--std-ref-iter)
# ---------------------------------------------------------------------------------------------------

STD_ITER = {
    'buf': ('xs.iter()', 'Int'), 'slb': ('(&xs[..]).iter()', 'Int'), 'sla': ('(&xs[..]).iter()', 'Int'),
    'arr': ('xs.iter()', 'Int'), 'deq': ('xs.iter()', 'Int'), 'map': ('xs.values()', 'Int'),
    'rc': ('r.iter()', 'Int'), 'ref': ('(*r).iter()', 'Int'),
}


def std_program(src, op, site):
    s = SOURCES[src]
    if op in s.get('opna', {}):
        return None, s['opna'][op]
    if op not in ('nxt', 'none') and op not in s['ops']:
        return None, f'{OP_DOC[op]} does not apply to {s["doc"]}'
    if site not in ('loc', 'fld', 'clo'):
        return None, 'site not generated for std cursors'
    call, elem = STD_ITER[src]
    items = list(s['uses']) + ['use std::iter::{Iterator};']
    if op == 'wf':
        items += s['helpers']
    opst = {'nxt': 'let y = it.next();', 'none': ''}[op] if op in ('nxt', 'none') else s['ops'][op]
    # `HashMap::values()` yields `V`, a copy, not `&V`: its item is read as one (`*r` was W-Type
    # `Int cannot be dereferenced` in every `std-map-*` row, e.g. `std-map-none-loc`).
    U = lambda e: use('cpy' if src == 'map' else 'ref', e, elem)
    body = list(s['setup']) + [f'let it = {call};', 'let x = it.next();']
    if site == 'loc':
        body += [opst, U('x')]
    elif site == 'fld':
        items.append('struct Hold<X> {\n    x: X,\n}')
        body += ['let h = Hold { x };', opst, 'let Hold { x: y } = h;', U('y')]
    else:
        body += [f'let k = || {U("x")};', opst, 'k()']
    body = [b for b in body if b]
    alloc = s.get('alloc', True)
    return ('\n'.join(items) + f'\n\nfn main() -> Int{" with Alloc" if alloc else ""} {{\n' + '\n'.join(indent(body))
            + '\n}\n', None)


def programs():
    rows = []  # (id, program or None, extension)
    for src in SOURCES:
        for item in ITEMS:
            for op in OPS:
                for site in SITES:
                    rid = f'{src}-{item}-{op}-{site}'
                    prog, why = program(src, item, op, site)
                    rows.append((rid, prog, '.weir'))
    for src in HS_EFFECT:
        for item in ITEMS:
            for op in OPS:
                for site in SITES:
                    rid = f'{src}-{item}-{op}-{site}'
                    prog, why = hs_program(src, item, op, site)
                    rows.append((rid, prog, '.weir'))
    for rid, prog, ext, note in xroutes.routes():
        rows.append((rid, prog, ext))
    for src in STD_ITER:
        for op in OPS:
            for site in SITES:
                prog, why = std_program(src, op, site)
                rows.append((f'std-{src}-{op}-{site}', prog, '.weir'))
    for rid, prog, why, written in stdroutes.routes():
        rows.append((rid, prog, '.weir'))
    return {f'{rid}{ext}': prog for rid, prog, ext in rows if prog is not None}


def main():
    if len(sys.argv) != 3 or sys.argv[1] != '--emit':
        sys.exit('usage: routes.py --emit DIR')
    os.makedirs(sys.argv[2], exist_ok=True)
    for row, text in programs().items():
        if re.search(r'-spn\.weir$', row) or 'x-spawn-ws' in row:
            text = task_port(row, text)
        with open(os.path.join(sys.argv[2], f'handout-{row}'), 'w') as f:
            f.write(text)


if __name__ == '__main__':
    main()
