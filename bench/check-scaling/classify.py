#!/usr/bin/env python3
# Classes `perf script -F ip,sym --no-inline` output by term (docs/research/check-scaling.md).
"""Usage: classify.py <perf script output>. Share of samples under each term, the first class a stack matches."""
import sys, re
classes = [
    ("type walks (Walk-keyed Index queries, drop rows)", re.compile(r"Seen>::visit|index::Walk>|Index>::(ref_regions_in|owns_in|named_owns|fields_own|is_copy_in|is_fix_in|portable_in|carries_borrow_in|has_mut_borrow_in|interior_mut|exclusive_mut|holds_variant|writes_variant|may_write|holds_elements|holds_code|synchronised|shape_behind|any_field|any_variant_field|named_any|parts|opaque|destr|glue_of|repoints)|Checker>::drop_row")),
    ("exit joins (join_exit)", re.compile(r"Checker>::join_exit")),
    ("flow merges (merge)", re.compile(r"Checker>::merge\b|Checker>::merge$")),
    ("surface elaboration", re.compile(r"weir::surface::")),
    ("checker, other", re.compile(r"weir::check::")),
]
samples = []
cur = []
for line in open(sys.argv[1]):
    line = line.strip()
    if not line:
        if cur:
            samples.append(cur)
        cur = []
        continue
    cur.append(line)
if cur:
    samples.append(cur)
counts = {c[0]: 0 for c in classes}
other = 0
for s in samples:
    for name, rx in classes:
        if any(rx.search(f) for f in s):
            counts[name] += 1
            break
    else:
        other += 1
n = len(samples)
for name, _ in classes:
    print(f"{counts[name] / n * 100:5.1f}%  {name}")
print(f"{other / n * 100:5.1f}%  other")
print(f"{n} samples")
