//! What inlay hints and signature help read off a text or an analysis, computed once and shared
//! by every request until it is superseded: a text's lossless tree (`tree`; a document's, or a
//! declaration's file, often a std module) and a user file's checked types (`types`). Signature
//! help runs on every `(` and `,` and inlay hints on every scroll, and neither changes what it
//! reads. Each memo keeps the last `KEPT` entries; a hit is an equality of texts, or the same
//! analysis, never a guess.

use std::sync::{Arc, Mutex, Weak};

use crate::Analysis;
use crate::check::{Explanation, Watch};
use crate::surface::read::cst::Node;
use crate::surface::read::parse;
use crate::syntax::FileId;

/// How many texts and analyses each memo keeps: the open documents' and the declarations'
/// files a session moves between.
const KEPT: usize = 16;

/// The last `KEPT` entries of a memo, most recent last.
struct Lru<K, V>(Mutex<Vec<(K, V)>>);

impl<K, V: Clone> Lru<K, V> {
    const fn new() -> Self {
        Lru(Mutex::new(Vec::new()))
    }

    fn get(&self, hit: impl Fn(&K) -> bool) -> Option<V> {
        let mut kept = self.0.lock().unwrap_or_else(|e| e.into_inner());
        let at = kept.iter().position(|(k, _)| hit(k))?;
        let entry = kept.remove(at);
        let v = entry.1.clone();
        kept.push(entry);
        Some(v)
    }

    fn put(&self, k: K, v: V) {
        let mut kept = self.0.lock().unwrap_or_else(|e| e.into_inner());
        if kept.len() == KEPT {
            kept.remove(0);
        }
        kept.push((k, v));
    }
}

static TREES: Lru<Arc<str>, Arc<Node>> = Lru::new();

/// The lossless tree of surface text `text`, parsed on its first request.
pub(super) fn tree(text: &str) -> Arc<Node> {
    if let Some(t) = TREES.get(|k| **k == *text) {
        return t;
    }
    let t = Arc::new(parse::parse(FileId::ENTRY, text).0);
    TREES.put(text.into(), Arc::clone(&t));
    t
}

/// An analysis and one of its files.
type Of = (Weak<Analysis>, FileId);

static TYPES: Lru<Of, Arc<Explanation>> = Lru::new();

/// The types the check of `an` gives the expressions of user file `file`
/// (`Analysis::explain_types_watched` over the whole file), checked on the first request. The
/// outer `None` once `watch` cancels that check; the inner when the program did not elaborate.
pub(super) fn types(
    an: &Arc<Analysis>,
    file: FileId,
    watch: Watch<'_>,
) -> Option<Option<Arc<Explanation>>> {
    let same = |(w, f): &Of| *f == file && std::ptr::eq(w.as_ptr(), Arc::as_ptr(an));
    if let Some(ex) = TYPES.get(same) {
        return Some(Some(ex));
    }
    let len = an.sources().text(file).map_or(0, |t| t.len() as u32);
    let Ok(ex) = an.explain_types_watched(file, (0, len), Some(watch))? else {
        return Some(None);
    };
    let ex = Arc::new(ex);
    TYPES.put((Arc::downgrade(an), file), Arc::clone(&ex));
    Some(Some(ex))
}

#[cfg(test)]
mod tests {
    use std::sync::atomic::AtomicBool;

    use super::*;
    use crate::surface::NoFiles;
    use crate::syntax::SurfaceTy;

    /// A text read again is the tree read before; another text has its own.
    #[test]
    fn a_text_is_parsed_once() {
        let a = "fn reads_tree_a() {}\n";
        let first = tree(a);
        let copy = String::from(a);
        assert!(Arc::ptr_eq(&first, &tree(&copy)));
        assert!(!Arc::ptr_eq(&first, &tree("fn reads_tree_b() {}\n")));
    }

    /// An analysis's file is typed once; another analysis of the same file has its own types.
    #[test]
    fn a_files_types_are_its_analysis_own() {
        let cancel = AtomicBool::new(false);
        let watch = Watch {
            cancel: &cancel,
            progress: &|_| {},
        };
        let an = |src| Arc::new(Analysis::new_surface("reads_types.weir", src, &NoFiles));
        let types = |an: &Arc<Analysis>| {
            let file = an.entry_file();
            types(an, file, watch)
                .expect("not cancelled")
                .expect("elaborated")
        };
        let shown = |ex: &Explanation| -> Vec<String> {
            (ex.expr_types().iter())
                .map(|e| SurfaceTy(&e.ty).to_string())
                .collect()
        };
        let int = an("fn main() {\n    let a = 1;\n}\n");
        let first = types(&int);
        assert!(Arc::ptr_eq(&first, &types(&int)));
        assert!(
            shown(&first).contains(&"Int".to_string()),
            "{:?}",
            shown(&first)
        );
        let boolean = an("fn main() {\n    let a = true;\n}\n");
        let other = types(&boolean);
        assert!(
            shown(&other).contains(&"Bool".to_string()),
            "{:?}",
            shown(&other)
        );
        assert!(!shown(&other).contains(&"Int".to_string()));
    }
}
