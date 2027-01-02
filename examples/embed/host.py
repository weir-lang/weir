"""The library of stats.weir from Python: `python3 host.py ./libstats.so`.

It prints what `host.c` prints. A panic of the library ends the process, with its message on
standard error: a Python program defines no C function that could hear of it.
"""

import ctypes
import sys
from ctypes import POINTER, Structure, c_char_p, c_double, c_int64, c_size_t, c_uint64

lib = ctypes.CDLL(sys.argv[1])


def function(name, result, *takes):
    f = getattr(lib, name)
    f.restype, f.argtypes = result, takes
    return f


# Each as the header declares it: a view is a pointer and how many it points at.
about = function("stats_about", c_char_p)
parse = function("stats_parse", c_int64, c_char_p, c_size_t, POINTER(c_double), c_size_t)
median = function("stats_median", c_double, POINTER(c_double), c_size_t)
normalise = function("stats_normalise", None, POINTER(c_double), c_size_t)
total = function("stats_total", c_int64, POINTER(c_int64), c_size_t)


class Handle(Structure):
    """The header's `stats_Sample`: a type of its own, so that no other handle is taken for one."""

    _fields_ = [("handle", c_uint64)]


class Sample:
    """A handle of the library's, ended with the `with` that has it."""

    new = function("stats_sample_new", Handle)
    add_all = function("stats_sample_add", None, Handle, POINTER(c_double), c_size_t)
    middle = function("stats_sample_median", c_double, Handle)
    end = function("stats_sample_end", c_uint64, Handle)

    def __enter__(self):
        self.handle = Sample.new()
        return self

    def __exit__(self, *_):
        self.count = Sample.end(self.handle)

    def add(self, *xs):
        Sample.add_all(self.handle, (c_double * len(xs))(*xs), len(xs))

    def median(self):
        return Sample.middle(self.handle)


def totalled(*xs):
    return total((c_int64 * len(xs))(*xs), len(xs))


print(about().decode())
v = (c_double * 4)()
text = b"3 -8 1.5\n4"
n = parse(text, len(text), v, len(v))
print(f"{n} numbers, median {median(v, len(v)):.2f}")
normalise(v, len(v))
print(*(f"{x:.2f}" for x in v))
print(parse(b"12 x", 4, v, len(v)), totalled(1, 2, 3), totalled(2**63 - 1, 1))
with Sample() as s:
    s.add(5, 1)
    s.add(2)
    middle = s.median()
print(f"{middle:.2f} of {s.count}")
