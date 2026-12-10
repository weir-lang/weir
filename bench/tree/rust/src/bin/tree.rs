// The Rust twin of bench/tree/tree_safe.weir and tree_fast.weir: a B+tree `u64 -> u64` with
// 1 KiB leaves (`len`, 63 keys, 63 values, `next`) and 512 B inner nodes (`len`, 31 keys, 32
// children) in two `Vec`s indexed by `u32`-sized ids, unused key slots holding `u64::MAX` so the
// in-node search is a branch-free count over the whole column. Written as idiomatic safe Rust:
// indexing is bounds checked where LLVM cannot prove it.
// Two variants measure what Weir cannot write (docs/research/tree-spike.md): `--cfg nohints`
// drops the split path's `#[cold]` and `#[inline(never)]`, `--cfg prefetch` prefetches the next
// leaf's values while a scan sums the current leaf's.
#![allow(unexpected_cfgs)]
#[path = "../workload.rs"]
mod workload;

const LCAP: usize = 63;
const ICAP: usize = 31;
const DEPTH: usize = 16;

#[repr(C, align(64))]
#[derive(Clone, Copy)]
struct Leaf {
    len: u64,
    keys: [u64; LCAP],
    vals: [u64; LCAP],
    next: u64,
}

#[repr(C, align(64))]
#[derive(Clone, Copy)]
struct Inner {
    len: u64,
    keys: [u64; ICAP],
    kids: [u64; ICAP + 1],
}

const NONE: u64 = u64::MAX;
const EMPTY_LEAF: Leaf = Leaf { len: 0, keys: [u64::MAX; LCAP], vals: [0; LCAP], next: NONE };
const EMPTY_INNER: Inner = Inner { len: 0, keys: [u64::MAX; ICAP], kids: [0; ICAP + 1] };

struct Tree {
    leaves: Vec<Leaf>,
    inners: Vec<Inner>,
    root: u64,
    height: usize,
    count: u64,
}

// How many keys are below `k`: the column is padded with `u64::MAX`.
#[inline(always)]
fn below(keys: &[u64], k: u64) -> usize {
    let mut c = 0;
    for &x in keys {
        c += (x < k) as usize;
    }
    c
}

// How many keys are at most `k`.
#[inline(always)]
fn upto(keys: &[u64], k: u64) -> usize {
    let mut c = 0;
    for &x in keys {
        c += (x <= k) as usize;
    }
    c
}

impl Tree {
    fn leaf_of(&self, k: u64) -> usize {
        let mut id = self.root as usize;
        for _ in 0..self.height {
            let n = &self.inners[id];
            id = n.kids[upto(&n.keys, k)] as usize;
        }
        id
    }

    // A separator `key` and its right child `kid` inserted at slot `at` of inner `id`, which
    // has room.
    fn inner_put(&mut self, id: usize, at: usize, key: u64, kid: u64) {
        let n = &mut self.inners[id];
        let len = n.len as usize;
        n.keys.copy_within(at..len, at + 1);
        n.kids.copy_within(at + 1..len + 1, at + 2);
        n.keys[at] = key;
        n.kids[at + 1] = kid;
        n.len += 1;
    }

    #[cfg_attr(not(nohints), cold)]
    #[cfg_attr(not(nohints), inline(never))]
    fn split(&mut self, path: &[(usize, usize); DEPTH], leaf: usize, pos: usize, k: u64, v: u64) {
        let right = self.leaves.len();
        self.leaves.push(EMPTY_LEAF);
        let (l, r) = self.leaves.split_at_mut(right);
        let (l, r) = (&mut l[leaf], &mut r[0]);
        let half = LCAP / 2;
        let moved = LCAP - half;
        r.keys[..moved].copy_from_slice(&l.keys[half..]);
        r.vals[..moved].copy_from_slice(&l.vals[half..]);
        l.keys[half..].fill(u64::MAX);
        r.len = moved as u64;
        l.len = half as u64;
        r.next = l.next;
        l.next = right as u64;
        let (t, p) = if pos <= half { (l, pos) } else { (r, pos - half) };
        let len = t.len as usize;
        t.keys.copy_within(p..len, p + 1);
        t.vals.copy_within(p..len, p + 1);
        t.keys[p] = k;
        t.vals[p] = v;
        t.len += 1;
        let sep = self.leaves[right].keys[0];
        self.grow(path, sep, right as u64);
    }

    // Puts separator `sep` with right child `kid` into the parents along `path`, splitting full
    // inner nodes, and a new root above the old one when the root split.
    fn grow(&mut self, path: &[(usize, usize); DEPTH], mut sep: u64, mut kid: u64) {
        let mut level = self.height;
        while level > 0 {
            level -= 1;
            let (id, at) = path[level];
            if (self.inners[id].len as usize) < ICAP {
                self.inner_put(id, at, sep, kid);
                return;
            }
            // Split a full inner node: keys[..half] stay, keys[half] goes up, the rest move.
            let right = self.inners.len();
            self.inners.push(EMPTY_INNER);
            let (l, r) = self.inners.split_at_mut(right);
            let (l, r) = (&mut l[id], &mut r[0]);
            let half = ICAP / 2;
            let up = l.keys[half];
            let moved = ICAP - half - 1;
            r.keys[..moved].copy_from_slice(&l.keys[half + 1..]);
            r.kids[..moved + 1].copy_from_slice(&l.kids[half + 1..]);
            l.keys[half..].fill(u64::MAX);
            l.len = half as u64;
            r.len = moved as u64;
            if at <= half {
                self.inner_put(id, at, sep, kid);
            } else {
                self.inner_put(right, at - half - 1, sep, kid);
            }
            sep = up;
            kid = right as u64;
        }
        let root = self.inners.len();
        let mut n = EMPTY_INNER;
        n.len = 1;
        n.keys[0] = sep;
        n.kids[0] = self.root;
        n.kids[1] = kid;
        self.inners.push(n);
        self.root = root as u64;
        self.height += 1;
    }

    #[allow(dead_code)]
    fn remove(&mut self, k: u64) -> Option<u64> {
        let id = self.leaf_of(k);
        let l = &mut self.leaves[id];
        let pos = below(&l.keys, k);
        if pos >= LCAP || l.keys[pos] != k {
            return None;
        }
        let v = l.vals[pos];
        let len = l.len as usize;
        l.keys.copy_within(pos + 1..len, pos);
        l.vals.copy_within(pos + 1..len, pos);
        l.keys[len - 1] = u64::MAX;
        l.len -= 1;
        self.count -= 1;
        Some(v)
    }
}

impl workload::OrderedMap for Tree {
    fn load(keys: &[u64]) -> Tree {
        let mut leaves: Vec<Leaf> = Vec::with_capacity(keys.len() / LCAP + 1);
        let mut firsts: Vec<u64> = Vec::with_capacity(keys.len() / LCAP + 1);
        for chunk in keys.chunks(LCAP) {
            let mut l = EMPTY_LEAF;
            for (i, &k) in chunk.iter().enumerate() {
                l.keys[i] = k;
                l.vals[i] = k ^ 0x5555;
            }
            l.len = chunk.len() as u64;
            l.next = leaves.len() as u64 + 1;
            firsts.push(chunk[0]);
            leaves.push(l);
        }
        if let Some(last) = leaves.last_mut() {
            last.next = NONE;
        }
        let mut inners: Vec<Inner> = Vec::new();
        let mut level: Vec<u64> = (0..leaves.len() as u64).collect();
        let mut height = 0;
        while level.len() > 1 {
            let mut up = Vec::with_capacity(level.len() / (ICAP + 1) + 1);
            let mut upf = Vec::with_capacity(level.len() / (ICAP + 1) + 1);
            for (c, (ids, fs)) in level.chunks(ICAP + 1).zip(firsts.chunks(ICAP + 1)).enumerate() {
                let _ = c;
                let mut n = EMPTY_INNER;
                n.kids[..ids.len()].copy_from_slice(ids);
                n.keys[..ids.len() - 1].copy_from_slice(&fs[1..]);
                n.len = ids.len() as u64 - 1;
                up.push(inners.len() as u64);
                upf.push(fs[0]);
                inners.push(n);
            }
            level = up;
            firsts = upf;
            height += 1;
        }
        Tree { leaves, inners, root: level[0], height, count: keys.len() as u64 }
    }

    fn get(&self, k: u64) -> Option<u64> {
        let l = &self.leaves[self.leaf_of(k)];
        let pos = below(&l.keys, k);
        if pos < LCAP && l.keys[pos] == k { Some(l.vals[pos]) } else { None }
    }

    fn insert(&mut self, k: u64, v: u64) {
        let mut path = [(0usize, 0usize); DEPTH];
        let mut id = self.root as usize;
        for p in path.iter_mut().take(self.height) {
            let n = &self.inners[id];
            let at = upto(&n.keys, k);
            *p = (id, at);
            id = n.kids[at] as usize;
        }
        let l = &mut self.leaves[id];
        let pos = below(&l.keys, k);
        if pos < LCAP && l.keys[pos] == k {
            l.vals[pos] = v;
            return;
        }
        self.count += 1;
        let len = l.len as usize;
        if len < LCAP {
            l.keys.copy_within(pos..len, pos + 1);
            l.vals.copy_within(pos..len, pos + 1);
            l.keys[pos] = k;
            l.vals[pos] = v;
            l.len += 1;
        } else {
            self.split(&path, id, pos, k, v);
        }
    }

    fn scan(&self, from: u64, n: usize) -> u64 {
        let mut id = self.leaf_of(from);
        let mut i = below(&self.leaves[id].keys, from);
        let mut s = 0u64;
        let mut left = n;
        loop {
            let l = &self.leaves[id];
            #[cfg(prefetch)]
            if l.next != NONE {
                let p = self.leaves[l.next as usize].vals.as_ptr() as *const i8;
                for line in 0..8 {
                    // SAFETY: prefetching never faults; the address is inside a live leaf.
                    unsafe { core::arch::x86_64::_mm_prefetch::<{ core::arch::x86_64::_MM_HINT_T0 }>(p.add(line * 64)) };
                }
            }
            let len = l.len as usize;
            while i < len && left > 0 {
                s = s.wrapping_add(l.vals[i]);
                i += 1;
                left -= 1;
            }
            if left == 0 || l.next == NONE {
                return s;
            }
            id = l.next as usize;
            i = 0;
        }
    }

    fn count(&self) -> u64 {
        self.count
    }
}

fn main() {
    workload::run::<Tree>();
}
