// bbtree's single-threaded `unsync::BBTreeMap<u64, u64>` under bench/tree's workload.
#[path = "../../rust/src/workload.rs"]
mod workload;

use bbtree::unsync::BBTreeMap;
use bbtree::{Auto, Global};

struct Map(BBTreeMap<u64, u64>);

impl workload::OrderedMap for Map {
    fn load(keys: &[u64]) -> Map {
        Map(BBTreeMap::from_sorted_in(keys.iter().map(|&k| (k, k ^ 0x5555)), Auto, Global))
    }
    fn get(&self, k: u64) -> Option<u64> {
        self.0.get(&k).copied()
    }
    fn insert(&mut self, k: u64, v: u64) {
        self.0.insert(k, v);
    }
    fn scan(&self, from: u64, n: usize) -> u64 {
        self.0.range(from..).take(n).fold(0u64, |s, (_, v)| s.wrapping_add(*v))
    }
    fn count(&self) -> u64 {
        self.0.len() as u64
    }
}

fn main() {
    workload::run::<Map>();
}
