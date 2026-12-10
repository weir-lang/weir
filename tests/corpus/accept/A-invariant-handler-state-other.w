// corpus.md §5.W.11 A-invariant-handler-state-other ✅ R-Invariant: handler state may write a field no invariant atom names
// `hits` is in no atom of `Level`'s invariant, so the write needs no facts; `bump` still assumes `lvl <= 10`.
//~ OUTCOME value 248
struct Level: forget copy invariant lvl <= 10u8 { lvl: u8, hits: u8 }
fn bump(l: Level) -> u8 { add_proved(l.lvl, 245u8) }
effect Count { tail op next() -> u8; }
handler Counter(mut l: Level) for Count {
    tail next() { self.l.hits = 20u8; bump(self.l) }
}
fn main() -> u8 { with c = Counter(Level { lvl: 3u8, hits: 0u8 }) { c.next() } }
