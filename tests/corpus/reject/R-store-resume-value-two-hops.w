// corpus.md §5.K.155 R-store-resume-value-two-hops ❌ R-Store: a clause stores what `resume` gives it, a borrow the `with` body took, two dereferences past the state: where the store or the write lands is the walk of R-Store clause 9 (decision 16260)
//~ ERROR R-Store @7
//~ UNCHECKED violation frozen-referent
use std::buf::{Buf, Buf::new as buf_new, Buf::push as buf_push, Buf::index_mut_checked as buf_mut, Buf::index_ref_checked as buf_ref};
struct Tok: forget { x: Int, y: Int, a: Array[1] Int }
effect F { linear op go() -> Unit; }
handler H[al: Alloc](mut q: &mut Option<&mut &Tok>) for F { linear go() cont k { let v: &Tok = resume k(()); match &mut (*self.q) { Some(e4) => { let o1 = replace(&mut (*(*e4)), v); () }, None => () }; v }  }
effect Kf { linear op kl(t: &mut Box[_] Buf<Tok>) -> Unit; }
handler HK[pn: Panic] for Kf { linear kl(t: &mut Box[_] Buf<Tok>) cont k { let e2 = buf_mut<Tok>[pn](&mut (*(*t)), 0usize); (*e2).x = 5; (*e2).a = [5]; (); resume k(()) }  }
fn ap(f: fn() -> Int) -> Int { f() }
fn main[al: Alloc, fr: Free, pn: Panic]() -> Int { let z = Tok { x: 7, y: 7, a: [7] }; let u = Tok { x: 4, y: 4, a: [4] }; let i3: &Tok = &z; let t: Box[_] Buf<Tok> = new[al] ({ let b1 = buf_new<Tok>[al](); buf_push<Tok>[al](&mut b1, u); b1 }); let p: Option<&mut &Tok> = Some<&mut &Tok>(&mut i3);
let o9 = with h = H[al](&mut p) { h.go(); let e2 = buf_mut<Tok>[pn](&mut (*t), 0usize); &(*e2) };
with hk = HK[pn] { hk.kl(&mut t) };
let r9 = ap(|| -> Int { match &p { Some(e4) => { (*(*(*e4))).x }, None => 0 } });
destroy[fr] t;  r9 }
