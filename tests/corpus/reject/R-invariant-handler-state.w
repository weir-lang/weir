// corpus.md §5.W.11 R-invariant-handler-state ❌ R-Invariant: a write to an invariant field of handler state
// Handler state has no field terms, so nothing shows that `20` keeps `lvl <= 10`; run unchecked, `bump`'s `add_proved` relies on the invariant and overflows (decision 460; hole, found by review).
//~ ERROR R-Invariant @9
//~ UNCHECKED violation fact
struct Level: forget copy invariant lvl <= 10u8 { lvl: u8, hits: u8 }
fn bump(l: Level) -> u8 { add_proved(l.lvl, 245u8) }
effect Count { tail op next() -> u8; }
handler Counter(mut l: Level) for Count {
    tail next() { self.l.lvl = 20u8; bump(self.l) }
}
fn main() -> u8 { with c = Counter(Level { lvl: 3u8, hits: 0u8 }) { c.next() } }
