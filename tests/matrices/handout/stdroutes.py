"""stdroutes.py: the `sr-*` rows of routes.py: std's own `iter()` cursors, which yield `&T`
since decision 6935, through each adapter, with the source changed while an item (or what an adapter
made of it) is held, and the item kept at each site.

Row id `sr-<src>-<adapter>-<op>-<site>`:
  src      buf (`Buf<Int>`), slb (a slice of it), sla (a slice of an array), arr (an array), deq (`Deque`)
  adapter  raw (`next` itself), filter, map (`map(|r| r)`), take, zip (with a second buffer's
           `iter()`), chain (likewise), copied, collect (`Buf<&Int>`)
  op       wo (write through the owner), wb (through another `&mut`), wf (through a call taking `&mut`),
           push (40 reallocating pushes), clear (`clear()`; a `Deque`, which has none, pops every element),
           trunc (`truncate(0)`), sort, itm (a write through the
           same buffer's `iter_mut()`), dstr (`destroy`), mv (a move), nxt (the next pull), none
  site     loc (a local), ret (a fn's result: the fn makes the cursor over its parameter), fld (a struct
           field), clo (a closure capture), spn (a task reading it beside the body; routes.py's
           `task_port`); the `spawn_local` sites spr, spw are retired (decision 13272)
"""

BUF_OPS = dict(
    wo='if 0usize < xs.len() { xs[0] = 9 };',
    wb='let m = &mut xs;\nif 0usize < m.len() { m[0] = 9 };',
    wf='wr(&mut xs);',
    push='let j = 0;\nwhile j < 40 {\n    xs.push(5);\n    j = j +% 1;\n};',
    clear='xs.clear();',
    trunc='xs.truncate(0usize);',
    sort='xs.sort();',
    itm='for e in xs.iter_mut() { *e = 9 };',
    dstr='destroy xs;',
    mv='let ys2 = xs;',
)
ARR_OPS = dict(
    wo='xs[0] = 9;',
    wb='let m = &mut xs;\nm[0] = 9;',
    wf='wr(&mut xs);',
    itm='for e in xs.iter_mut() { *e = 9 };',
    dstr='destroy xs;',
    mv='let ys2 = xs;',
)
DEQ_OPS = dict(
    wo='if let Some(e) = xs.get_mut(0usize) { *e = 9 };',
    wb='let m = &mut xs;\nif let Some(e) = m.get_mut(0usize) { *e = 9 };',
    wf='wr(&mut xs);',
    push='let j = 0;\nwhile j < 40 {\n    xs.push_back(5);\n    j = j +% 1;\n};',
    clear='while 0usize < xs.len() {\n    let e = xs.pop_front();\n};',
    itm='for e in xs.iter_mut() { *e = 9 };',
    dstr='destroy xs;',
    mv='let ys2 = xs;',
)

BUF_SETUP = ['let xs: Buf<Int> = Buf::new();', 'xs.push(3);', 'xs.push(4);']
ARR_SETUP = ['let xs: [Int; 4] = [3, 4, 5, 6];']
DEQ_SETUP = ['let xs: Deque<Int> = Deque::new();', 'xs.push_back(3);', 'xs.push_back(4);']

SRC = {
    'buf': dict(uses=['use std::buf::{Buf};'], setup=BUF_SETUP, ops=BUF_OPS, call='xs.iter()',
                pty='&Buf<Int>', parg='&xs', pcall='s.iter()', alloc=True,
                wr='fn wr(b: &mut Buf<Int>) {\n    if 0usize < b.len() { b[0] = 9 }\n}'),
    'slb': dict(uses=['use std::buf::{Buf};'], setup=BUF_SETUP, ops=BUF_OPS, call='(&xs[..]).iter()',
                pty='&[Int]', parg='&xs[..]', pcall='s.iter()', alloc=True,
                wr='fn wr(b: &mut Buf<Int>) {\n    if 0usize < b.len() { b[0] = 9 }\n}'),
    'sla': dict(uses=[], setup=ARR_SETUP, ops=ARR_OPS, call='(&xs[..]).iter()', pty='&[Int]',
                parg='&xs[..]', pcall='s.iter()', alloc=False,
                wr='fn wr(b: &mut [Int; 4]) {\n    b[0] = 9\n}'),
    'arr': dict(uses=[], setup=ARR_SETUP, ops=ARR_OPS, call='xs.iter()', pty='&[Int; 4]', parg='&xs',
                pcall='s.iter()', alloc=False, wr='fn wr(b: &mut [Int; 4]) {\n    b[0] = 9\n}'),
    'deq': dict(uses=['use std::deque::{Deque};'], setup=DEQ_SETUP, ops=DEQ_OPS, call='xs.iter()',
                pty='&Deque<Int>', parg='&xs', pcall='s.iter()', alloc=True,
                wr='fn wr(b: &mut Deque<Int>) {\n    if let Some(e) = b.get_mut(0usize) { *e = 9 }\n}'),
}
ADAPTERS = ['raw', 'filter', 'map', 'take', 'zip', 'chain', 'copied', 'collect']
OPS = ['wo', 'wb', 'wf', 'push', 'clear', 'trunc', 'sort', 'itm', 'dstr', 'mv', 'nxt', 'none']
SITES = ['loc', 'ret', 'fld', 'clo', 'spn']
OPNA = {'push': 'an array does not grow', 'clear': 'an array has no `clear`',
        'trunc': 'no `truncate` here', 'sort': 'no `sort` here'}


def adapt(call, ad):
    """The cursor expression over `call` and the type of what one pull gives."""
    return {
        'raw': (call, 'Option<&Int>'),
        'filter': (f'{call}.filter(|r| **r > 0)', 'Option<&Int>'),
        'map': (f'{call}.map(|r| r)', 'Option<&Int>'),
        'take': (f'{call}.take(2usize)', 'Option<&Int>'),
        'zip': (f'{call}.zip(ys.iter())', 'Option<(&Int, &Int)>'),
        'chain': (f'{call}.chain(ys.iter())', 'Option<&Int>'),
        'copied': (f'{call}.copied()', 'Option<Int>'),
        'collect': (f'{call}.collect()', 'Buf<&Int>'),
    }[ad]


def use(ad, e):
    if ad == 'zip':
        return f'match {e} {{ Some((a, b)) => *a, None => 0 }}'
    if ad == 'copied':
        return f'match {e} {{ Some(v) => v, None => 0 }}'
    if ad == 'collect':
        return f'if 0usize < {e}.len() {{ *{e}[0] }} else {{ 0 }}'
    return f'match {e} {{ Some(r) => *r, None => 0 }}'


def indent(stmts, n=4):
    out = []
    for st in stmts:
        if not st:
            continue
        for line in st.split('\n'):
            out.append(' ' * n + line if line else '')
    return out


OUT = {'spn': ('let out = atomic(0);', 'NurseryOn', 'spawn', lambda u: f'out.store({u}, SeqCst)',
               'out.load(SeqCst)')}


def program(src, ad, op, site):
    s = SRC[src]
    if op not in ('nxt', 'none') and op not in s['ops']:
        return None, OPNA.get(op, f'{op} does not apply to {src}')
    if op == 'nxt' and ad == 'collect':
        return None, '`collect` leaves no cursor to pull'
    if site == 'spn' and ad in ('filter', 'map'):
        # Whatever the item does (`sr-arr-filter-none-spn`, the reader storing 1, or no reader at
        # all): R-Canon refused the closure's `impl Fn1` (`row {diverge}`) in a function whose row
        # a `NurseryOn` (or a call to one) gives `diverge`; the rows stay out as at the base.
        return None, 'a closure adapter beside an executor is refused by R-Canon (`row {diverge}`)'
    two = ad in ('zip', 'chain')
    items = list(s['uses'])
    if (two or ad == 'collect') and 'use std::buf::{Buf};' not in items:
        items.append('use std::buf::{Buf};')
    items.append('use std::iter::{Iterator};')
    if op == 'wf':
        items.append(s['wr'])
    opst = {'nxt': 'let y2 = it.next();', 'none': ''}.get(op) or s['ops'].get(op, '')
    pre = list(s['setup'])
    if two:
        pre += ['let ys: Buf<Int> = Buf::new();', 'ys.push(7);']
    expr, ty = adapt(s['call'], ad)
    pull = ['let x = it;'] if ad == 'collect' else ['let x = it.next();']
    mk = [f'let it: Buf<&Int> = {expr};'] if ad == 'collect' else [f'let it = {expr};']
    U = lambda e: use(ad, e)
    body = list(pre)
    if site == 'ret':
        pexpr, _ = adapt(s['pcall'], ad)
        extra = ', ys: &Buf<Int>' if two else ''
        pexpr = pexpr.replace('ys.iter()', 'ys.iter()')
        row = ' with Alloc' if ad == 'collect' else ''
        if ad == 'collect':
            fbody = f'    let it: Buf<&Int> = {pexpr};\n    it'
        else:
            nx = '\n    let y2 = it.next();' if op == 'nxt' else ''
            fbody = f'    let it = {pexpr};\n    let x = it.next();{nx}\n    x'
        items.append(f'fn first(s: {s["pty"]}{extra}) -> {ty}{row} {{\n{fbody}\n}}')
        body += [f'let x = first({s["parg"]}{", &ys" if two else ""});']
        if op != 'nxt':
            body.append(opst)
        body.append(U('x'))
    elif site in ('loc', 'fld', 'clo'):
        body += mk + pull
        if site == 'fld':
            items.append('struct Hold<X> {\n    x: X,\n}')
            body += ['let h = Hold { x };', opst, 'let Hold { x: y } = h;', U('y')]
        elif site == 'clo':
            body += [f'let k = || {U("x")};', opst, 'k()']
        else:
            body += [opst, U('x')]
    elif site == 'spn':
        o = OUT[site]
        body += mk + pull + [o[0], f'with n = {o[1]} {{\n    n.{o[2]}(|| {{ {o[3](U("x"))} }});\n'
                             + '\n'.join(indent([opst])) + '\n};', o[4]]
    body = [b for b in body if b]
    alloc = s['alloc'] or two or ad == 'collect' or site == 'spn'
    main = f'fn main() -> Int{" with Alloc" if alloc else ""} {{\n' + '\n'.join(indent(body)) + '\n}'
    return '\n'.join(items) + '\n\n' + main + '\n', None


def routes():
    """(id, program or None, reason or None, written values) per row."""
    for src in SRC:
        for ad in ADAPTERS:
            for op in OPS:
                for site in SITES:
                    prog, why = program(src, ad, op, site)
                    yield f'sr-{src}-{ad}-{op}-{site}', prog, why, {9}
