#!/usr/bin/env python3
"""The callee half of the holder-write matrix (decision 6724, rule 42).

A write through the `&mut` a handle's payload holds, reached through a shared borrow of the
holder `b` handed to code: holder kind (`Rc`, `alloc_ref` cell, pool node) x who writes (a
callee, a callee's callee, a callback, a closure called by name, a closure capturing the
argument, a clause) x who reads after (the writer itself through what it
was given, the caller through the argument's root, through another shared borrow `v = &b`
taken before, through a shared reborrow `s = &*b.r` of the target taken before) x the
argument's form (`&b`, `w = &b`, a reborrow `&*w`, a struct field holding `&b`). Program names:
<kind>-<writer>-<reader>-<arg>. Neighbours (`n-` rows): the read before the write.

Subject rules: R-Loan W-ClosureBorrow W-Type

usage: routes.py --emit DIR (writes DIR/holder-write-<row>.w); `just matrices holder-write` checks every program
and runs the monitors over the accepted ones (scripts/matrices.py, tests/matrices/list.txt). Results history
(results-callee-<tag>.txt): spikes/holder-write/.

Three parts:
  orig: the kinds and writers above (528 rows, the matrix of commit d9fdbea19).
  mtx:  the original writers over two `Mutex` kinds, the `&mut` in a `Mutex` payload reached
        only by `l.with_lock` on a `Lock` capability: `mtx` (parameter `&Mutex[S2]`) and `mtxr`
        (parameter `& &Mutex[S2]`, the holder a `&Mutex` local, as probes/viar-sound.w).
  new:  the routes fix 2e804ea78 opens, over every kind: a callee's caller that reads its own
        parameter after the inner call (`cal2r`), a callback through two forwarding callees
        (`cbh2`) or one that reads after (`cbhr`), drop glue writing through a field holding the
        borrow, read after `destroy`
        (`dg`), a handler's `finally` writing through a field holding it, read after the `with`
        (`fin`), a trait effect's op (`row {…}`) installed by `canon` (`trc`) or as a plain
        handler (`trh`).
A combination Core W cannot write (an `NX` with its reason) is not emitted. The `spawn_local`
child writers (`sp`, and `spc` calling the callee) are retired with same-thread children
(decision 13272).
"""
import os, sys

S = 'struct S2: forget { r: &mut Int }'


def lock(X, deref):
    """The `Mutex` kinds' write and read through a borrow X of the holder."""
    m = f'&**{X}' if deref else X
    return (lambda: f'l.with_lock({m}, |s: &mut S2| -> Unit {{ *s.r = 5 }})',
            lambda: f'l.with_lock({m}, |s: &mut S2| -> Int {{ *s.r }})')


# kind: main's caps, holder setup, end, parameter type, the payload `&mut` through a borrow X of
# the holder, through the holder itself, the caps a fn declares and passes; optionally the write
# and read through X (default `*via(X) = 5`, `*via(X)`), the caps a handler declares and is
# installed with, a trait op's row, the type a trait effect is instantiated at.
KINDS = {
    'rc': dict(caps='al: Alloc', mk='let b = rc[al](S2 { r: &mut n });', end='destroy b;',
               pt='&Rc[heap] S2', via=lambda X: f'(*{X}).r', hold='b.r', fc='', fa=''),
    'ref': dict(caps='al: Alloc', mk='let a = arena[al](); let b = alloc_ref(a, S2 { r: &mut n });',
                end='', pt='&Ref[_] S2', via=lambda X: f'(*{X}).r', hold='b.r', fc='', fa=''),
    'gen': dict(caps='al: Alloc, pa: Panic', mk='let p = pool[al](); let b = gen_new(p, S2 { r: &mut n });',
                end='destroy p;', pt='&Gen[_] S2', via=lambda X: f'(*[pa] *{X}).r', hold='(*[pa] b).r',
                fc='[pa: Panic]', fa='[pa]'),
    'mtx': dict(caps='l: Lock', mk='let b = mutex(S2 { r: &mut n });', end='destroy b;',
                pt='&Mutex[S2]', wr=lambda X: lock(X, False)[0](), rd=lambda X: lock(X, False)[1](),
                hold=None, fc='[l: Lock]', fa='[l]', row='Lock'),
    'mtxr': dict(caps='l: Lock', mk='let b0 = mutex(S2 { r: &mut n }); let b = &b0;', end='destroy b0;',
                 pt='& &Mutex[S2]', wr=lambda X: lock(X, True)[0](), rd=lambda X: lock(X, True)[1](),
                 hold=None, fc='[l: Lock]', fa='[l]', row='Lock'),
}
ORIG_KINDS = ['rc', 'ref', 'gen']
# The argument forms: setup lines, the argument, the root the caller reads through after (None:
# no local holds it).
ARGS = {
    'ab': ([], '&b', None),
    'w': (['let w = &b;'], 'w', 'w'),
    'rb': (['let w = &b;'], '&*w', 'w'),
    'sf': (['let hb = HB { f: &b };'], 'hb.f', 'hb.f'),
}
WRITERS = ['cal', 'cal2', 'cbh', 'clo', 'cap', 'cl']
NEW_WRITERS = ['cal2r', 'cbh2', 'cbhr', 'dg', 'fin', 'trc', 'trh']
READERS = ['self', 'w', 'v', 's']
SELF_ONLY = ('cal2r', 'cbhr')
NO_SELF = ('cap', 'dg', 'fin')
NEEDS_ROOT = ('cap',)


class NX(Exception):
    """A combination Core W cannot write: the reason."""


def program(kind, writer, reader, arg, before):
    K = KINDS[kind]
    pt = K['pt']
    if 'wr' in K:
        Wr, Rd = K['wr'], K['rd']
    else:
        Wr = lambda X: f'*{K["via"](X)} = 5'
        Rd = lambda X: f'*{K["via"](X)}'
    new = writer in NEW_WRITERS
    if writer in SELF_ONLY and reader != 'self':
        return None
    if writer in NO_SELF and reader == 'self':
        return None
    if writer in NEEDS_ROOT and arg == 'ab':
        return None
    if reader == 'w' and ARGS[arg][2] is None:
        return None
    if reader == 's' and K['hold'] is None:
        raise NX('the payload is reachable only inside `with_lock`: no shared reborrow `s` of the target outlives it')
    if new and arg == 'sf' and kind in ('ref', 'gen'):
        raise NX('a struct field names only `home` or `heap`, never the arena/pool region the handle lives in (W-Name)')
    if writer == 'dg' and kind in ('ref', 'gen'):
        raise NX('drop glue is a struct\'s: its field names only `home` or `heap`, never the arena/pool region (W-Name)')
    if writer == 'trc' and kind in ('ref', 'gen'):
        raise NX('a top-level `canon` cannot name the local arena/pool region the handle lives in')
    if writer == 'trh' and kind in ('ref', 'gen'):
        raise NX('an effect op\'s `&Ref[_]`/`&Gen[_]` is at `heap`, never the local arena/pool (W-Type; as `cl`)')
    if writer in ('cbh2', 'cbhr') and kind in ('ref', 'gen'):
        raise NX('a callback type `fn(&Ref[_] S2)`/`fn(&Gen[_] S2)` fixes the call\'s ambient region to `heap`, never the arena/pool (R-Home; as `cbh`)')
    items = [S]
    if arg == 'sf':
        items.append(f'struct HB: forget {{ f: {pt} }}')
    setup, A, root = ARGS[arg]
    selfread = reader == 'self'
    ret = 'Int' if selfread else 'Unit'
    wbody = f'{Wr("h")}; {Rd("h")}' if selfread else Wr('h')
    if before:
        wbody = f'let y = {Rd("h")}; {Wr("h")}; y' if selfread else wbody
    caps = K['caps']
    fc, fa = K['fc'], K['fa']
    # A handler's caps: the original kinds' clause handler takes none (as at d9fdbea19).
    hc, ha = (fc, fa) if kind not in ORIG_KINDS or writer == 'fin' else ('', '')
    row = K.get('row', '')
    pre = []
    inst = None
    # Who writes: the statement handing A on, binding its result to `x` where it reads.
    if writer == 'cal':
        items.append(f'fn wr{fc}(h: {pt}) -> {ret} {{ {wbody} }}')
        stmt = f'wr{fa}({A})'
    elif writer == 'cal2':
        items.append(f'fn wr{fc}(h: {pt}) -> {ret} {{ {wbody} }}')
        items.append(f'fn wr2{fc}(h: {pt}) -> {ret} {{ wr{fa}(h) }}')
        stmt = f'wr2{fa}({A})'
    elif writer == 'cal2r':
        items.append(f'fn wr{fc}(h: {pt}) -> Unit {{ {Wr("h")} }}')
        body2 = f'let y = {Rd("h")}; wr{fa}(h); y' if before else f'wr{fa}(h); {Rd("h")}'
        items.append(f'fn wr2{fc}(h: {pt}) -> Int {{ {body2} }}')
        stmt = f'wr2{fa}({A})'
    elif writer == 'cbh':
        items.append(f'fn apph(g: fn({pt}) -> {ret}, b: {pt}) -> {ret} {{ g(b) }}')
        stmt = f'apph(|h: {pt}| -> {ret} {{ {wbody} }}, {A})'
    elif writer == 'cbh2':
        items.append(f'fn apph(g: fn({pt}) -> {ret}, b: {pt}) -> {ret} {{ g(b) }}')
        items.append(f'fn apph2(g: fn({pt}) -> {ret}, b: {pt}) -> {ret} {{ apph(g, b) }}')
        stmt = f'apph2(|h: {pt}| -> {ret} {{ {wbody} }}, {A})'
    elif writer == 'cbhr':
        items.append(f'fn apph(g: fn({pt}) -> Unit, b: {pt}) -> Unit {{ g(b) }}')
        body2 = f'let y = {Rd("b")}; apph(g, b); y' if before else f'apph(g, b); {Rd("b")}'
        items.append(f'fn apph2{fc}(g: fn({pt}) -> Unit, b: {pt}) -> Int {{ {body2} }}')
        stmt = f'apph2{fa}(|h: {pt}| -> Unit {{ {Wr("h")} }}, {A})'
    elif writer == 'clo':
        pre.append(f'let k = |h: {pt}| -> {ret} {{ {wbody} }};')
        stmt = f'k({A})'
    elif writer == 'cap':
        if selfread or arg == 'ab':
            return None
        pre.append(f'let k = || -> Unit {{ {Wr(root)} }};')
        stmt = 'k()'
    elif writer == 'cl':
        if kind == 'gen':
            return None
        items.append(f'effect Poke {{ tail op poke(h: {pt}) -> {ret}; }}')
        items.append(f'handler HP{hc} for Poke {{ tail poke(h: {pt}) {{ {wbody} }} }}')
        inst = f'HP{ha}'
        stmt = f'c.poke({A})'
    elif writer == 'trh':
        items.append(f'effect Poke {{ tail op poke(h: {pt}) -> {ret} row {{{row}}}; }}')
        items.append(f'handler HP{hc} for Poke {{ tail poke(h: {pt}) {{ {wbody} }} }}')
        inst = f'HP{ha}'
        stmt = f'c.poke({A})'
    elif writer == 'trc':
        T = pt[1:].strip()
        items.append(f'effect Poke<T> {{ tail op poke(h: &T) -> {ret} row {{{row}}}; }}')
        items.append(f'handler HP{hc} for Poke<{T}> {{ tail poke(h: {pt}) {{ {wbody} }} }}')
        items.append(f'canon Poke<{T}> = HP;')
        inst = f'canon Poke<{T}>{ha}'
        stmt = f'c.poke({A})'
    elif writer == 'dg':
        items.append(f'struct D: destruct {{ f: {pt} }} drop{fc} {{ {Wr("self.f")} }}')
        stmt = f'let d = D {{ f: {A} }}; destroy{fa} d'
    elif writer == 'fin':
        items.append('effect Nop { tail op nop() -> Unit; }')
        # `mut f`: without it the write through the field is refused as a write of `self.f` (R-SharedState).
        items.append(f'handler HF{hc}(mut f: {pt}) for Nop {{ tail nop() {{ () }} finally {{ {Wr("self.f")} }} }}')
        stmt = f'with c = HF{ha}({A}) {{ c.nop() }}'
    else:
        raise KeyError(writer)
    # Who reads after.
    rd_setup = []
    if reader == 'self':
        read = None
    elif reader == 'w':
        if root is None:
            return None
        read = Rd(root)
    elif reader == 'v':
        rd_setup.append('let v = &b;')
        read = Rd('v')
    elif reader == 's':
        rd_setup.append(f'let s = &*{K["hold"]};')
        read = '*s'
    body = [f'let n = 0;', K['mk']] + rd_setup + setup + pre
    if inst is not None:
        if read is None:
            body.append(f'let x = with c = {inst} {{ {stmt} }};')
        elif before:
            body.append(f'let x = with c = {inst} {{ let y = {read}; {stmt}; y }};')
        else:
            body.append(f'let x = with c = {inst} {{ {stmt}; {read} }};')
    elif read is None:
        body.append(f'let x = {stmt};')
    elif before:
        body += [f'let x = {read};', f'{stmt};']
    else:
        body += [f'{stmt};', f'let x = {read};']
    if K['end']:
        body.append(K['end'])
    body.append('x')
    return '\n'.join(items) + f'\nfn main[{caps}]() -> Int {{\n' + '\n'.join('    ' + l for l in body) + '\n}\n'


def cells(kinds, writers):
    for kind in kinds:
        for writer in writers:
            for reader in READERS:
                for arg in ARGS:
                    for before in (False, True):
                        try:
                            src = program(kind, writer, reader, arg, before)
                        except NX as e:
                            src = e
                        if src is not None:
                            yield kind, writer, reader, arg, before, src


def programs():
    out = {}
    for part, kinds, writers in (('orig', ORIG_KINDS, WRITERS), ('mtx', ['mtx', 'mtxr'], WRITERS),
                                 ('new', list(KINDS), NEW_WRITERS)):
        for kind, writer, reader, arg, before, src in cells(kinds, writers):
            if isinstance(src, NX):
                continue
            out[f'{"n-" if before else ""}{kind}-{writer}-{reader}-{arg}.w'] = src
    return out


def main():
    if len(sys.argv) != 3 or sys.argv[1] != '--emit':
        sys.exit('usage: routes.py --emit DIR')
    os.makedirs(sys.argv[2], exist_ok=True)
    for row, src in programs().items():
        with open(os.path.join(sys.argv[2], 'holder-write-' + row), 'w') as f:
            f.write(src)


if __name__ == '__main__':
    main()
