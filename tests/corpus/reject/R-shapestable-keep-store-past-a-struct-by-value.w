// corpus.md §5.K.17 R-shapestable-keep-store-past-a-struct-by-value ❌ R-ShapeStable: an op that keeps its arguments is handed two elements of a buffer that a struct given by value borrows (decision 16994)
//~ ERROR R-ShapeStable @27
//~ UNCHECKED outcome
struct W: destruct {
    i: Int,
    m: Mutex[Option<&W>],
}

fn mk(i: Int) -> W { W { i: i, m: mutex<Option<&W>>(None<&W>()) } }

fn put_w[Lock: Lock](a: &W, b: &W) -> Unit {
    Lock.with_lock(&b.m, |p: &mut Option<&W>| -> Unit { *p = Some<&W>(a) })
}

effect Link<T> {
    tail op link(a: keep &T, b: keep &T) -> Unit;
}

handler LinkW[Lock: Lock] for Link<W> shared {
    tail link(a: &W, b: &W) { put_w[Lock](a, b) }
}

struct P<T>: destruct {
    xs: &Buf__std__buf<T>[home],
}

fn ff<T>[Link: Link<T> shared, Panic: Panic](p: P<T>) -> Unit { Link.link(Buf__std__buf__index_ref_checked<T>[Panic](p.xs, 0usize), Buf__std__buf__index_ref_checked<T>[Panic](p.xs, 1usize)); destroy p }

struct Outer<T>: destruct {
    p: P<T>[home],
}

fn main[Alloc: Alloc, Panic: Panic, Lock: Lock]() -> Int {
    let xs: Buf__std__buf<W>[_] = Buf__std__buf__new<W>[Alloc]();
    Buf__std__buf__push<W>[Alloc](&mut xs, mk(4));
    Buf__std__buf__push<W>[Alloc](&mut xs, mk(5));
    with __h1 = LinkW[Lock] {
        ()
    };
    let k = 0;
    loop {
        if k < 40 {
            Buf__std__buf__push<W>[Alloc](&mut xs, mk(k));
            k = add[Panic](k, 1);
        } else { break }
    };
    let __b1 = Buf__std__buf__index_ref_checked<W>[Panic](&xs, 1usize);
    let __t1 = Lock.with_lock(&(*__b1).m, |p: &mut Option<&W>| -> Int {
        match *p {
            Some(r) => r.i,
            None => 0,
        }
    });
    destroy xs;
    __t1
}

struct Buf__std__buf as Buf<T: linear>: destruct unsafe portable(T) {
    data: Ptr[home] T,
    len: usize,
    cap: usize,
} drop[Free: Free[home]] {
    unsafe {
        for i in 0usize..self.len { destroy_raw(ptr_offset(self.data, i)) };
        free_raw[Free](self.data, self.cap)
    }
}

fn grown__std__buf<T: linear>(cap: usize) -> usize {
    let size = size_of<T>();
    let least = if size == 0usize { 0usize } else { div_proved(32usize, size) };
    let more = saturating_add(saturating_mul(cap, 2usize), 1usize);
    if more < least { least } else { more }
}

pub fn Buf__std__buf__with_capacity<T: linear, r: region>[Alloc: Alloc[r]](cap: usize) -> Buf__std__buf<T>[r] {
    let data: Ptr[r] T = alloc_raw<T>[Alloc](cap);
    unsafe { Buf__std__buf<T> { data: data, len: 0usize, cap: cap } }
}

pub fn Buf__std__buf__new<T: linear, r: region>[Alloc: Alloc[r]]() -> Buf__std__buf<T>[r] { Buf__std__buf__with_capacity<T>[Alloc](0usize) }

pub fn Buf__std__buf__index_ref<T: linear, r: region>(__self: &Buf__std__buf<T>[r], i: usize) -> &{__self[i]} T requires i < __self.len { unsafe { ptr_ref(ptr_offset(__self.data, i)) } }

pub fn Buf__std__buf__index_ref_checked<T: linear, r: region>[Panic: Panic {panic: raise}](__self: &Buf__std__buf<T>[r], i: usize) -> &{__self[i]} T {
    if i < __self.len { Buf__std__buf__index_ref<T>(__self, i) } else { panic_bounds[Panic](i, __self.len) }
}

pub fn Buf__std__buf__push<T: drops {Alloc}, r: region>[Alloc: Alloc[r]](__self: &mut Buf__std__buf<T>[r], x: T) -> Unit {
    if __self.len == __self.cap {
        let cap = grown__std__buf<T>(__self.cap);
        let data = unsafe { realloc_raw[Alloc](__self.data, __self.cap, cap) } on_abort { destroy x };
        unsafe {
            __self.data = data;
            __self.cap = cap;
        }
    } else { () };
    unsafe {
        ptr_write(ptr_offset(__self.data, __self.len), x);
        __self.len = __self.len +% 1usize;
    }
}
