// corpus.md §5.K.1 A-handler-nested-field ✅ R-Clause After the first step, a path through handler state is typed by the field's struct, not by the handler's fields


//~ OUTCOME value 7
effect Get { tail op get() -> Int; }
struct Cfg: forget { n: Int }
handler Fixed(cfg: Cfg) for Get { tail get() { self.cfg.n } }
fn main() -> Int { with g = Fixed(Cfg { n: 7 }) { g.get() } }
//| handler Fixed(cfg: Cfg) for Get { tail get() { self.cfg.n } }
