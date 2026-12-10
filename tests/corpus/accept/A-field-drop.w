// corpus.md §5.K.2 A-field-drop ✅ R-DropRow

// Destroying a struct runs the drop glue of its owned fields.
//~ OUTCOME value ()
//~ TRACE close
struct File: destruct { fd: Int } drop { event("close") }
struct Wrap: destruct { f: File }
fn main() -> Unit { let w = Wrap { f: File { fd: 1 } }; destroy w }
//| struct Wrap: destruct { f: File }
//| let w = Wrap { f: File { fd: 1 } }; destroy w      // close
