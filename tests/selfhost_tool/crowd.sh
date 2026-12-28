#!/bin/sh
# crowd.sh: prints a program whose functions are asked for a hundred at a time, so that what lowers them
# cuts them among its threads (`native::replica`). What it writes and what that does is the same however many
# there are only where nothing one function left is met by the next.
cat <<'W'
use std::string::{println};

effect Left {
    fn note(n: Int);
}

effect Right {
    fn note(n: Int);
}

handler Lefts(mut last: Int) for Left with Stdout {
    fn note(n) {
        self.last = n;
        println(f"left {n}")
    }
}

handler Rights(mut last: Int) for Right with Stdout {
    fn note(n) {
        self.last = n;
        println(f"right {n}")
    }
}

struct L {
    n: Int,
} drop with Left {
    Left.note(self.n)
}

struct R {
    n: Int,
} drop with Right {
    Right.note(self.n)
}

// Each leads to the other. The `drop`s an `A` leads to are met `R`'s first, those of a `B` `L`'s, and a
// glue is handed the two handlers in an order that its callers, lowered elsewhere, have to know too.
struct A {
    next: Option<Box<B>>,
    l: L,
}

struct B {
    next: Option<Box<A>>,
    r: R,
}

#[inline(never)]
fn same(n: Int) -> Int {
    n
}

// The second function `main` asks for is `drops_b`, and the second that is then asked for the glue of `A`:
// the thread that lowers the one lowers the other, and has met a `B` first.
#[inline(never)]
fn drops_a(n: Int) with Alloc, Left, Right {
    let _a = A { next: None, l: L { n: same(n) } };
}

#[inline(never)]
fn drops_b(n: Int) with Alloc, Left, Right {
    let _b = B { next: None, r: R { n } };
}

fn sum_of(xs: &[u32]) -> u32 {
    let sum = 0u32;
    for &x in xs { sum = sum +% x *% x };
    sum
}
W
k=0
while [ $k -lt 100 ]; do
    cat <<W

#[inline(never)]
fn near_$k(n: Int) -> Int {
    n *% $((k + 3)) ^ $k
}
W
    # What boxes a closure is left by a thread that lowers apart, halfway, for the one that knows the program.
    if [ $((k % 7)) = 3 ]; then
        cat <<W

#[inline(never)]
fn far_$k(n: Int) -> Int with Alloc, Free {
    let m = near_$k(n);
    let add: Box<dyn Fn(Int) -> Int> = Box::new(|x| x +% m);
    add($k)
}
W
    else
        cat <<W

#[inline(never)]
fn far_$k(n: Int) -> Int {
    let xs = [n.wrap::<u32>(); 40];
    xs[$((k % 40))] = 0;
    if near_$k(n) == 1 { 0 } else { sum_of(&xs[..]).wrap::<Int>() }
}
W
    fi
    k=$((k + 1))
done
echo
echo 'fn main() with Alloc, Stdout {'
echo '    with Lefts(0);'
echo '    with Rights(0);'
echo '    let sum = 0;'
echo '    drops_a(1);'
echo '    drops_b(2);'
k=0
while [ $k -lt 100 ]; do
    echo "    sum = sum +% far_$k($k);"
    k=$((k + 1))
done
echo '    println(f"{sum}")'
echo '}'
