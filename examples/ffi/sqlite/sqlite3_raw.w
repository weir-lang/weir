// weir bind --row block --sym sqlite3_open,sqlite3_close,sqlite3_prepare_v2,sqlite3_bind_int64,sqlite3_bind_text,sqlite3_step,sqlite3_column_int64,sqlite3_column_text,sqlite3_column_bytes,sqlite3_finalize,sqlite3_errmsg --const SQLITE_OK,SQLITE_ROW,SQLITE_DONE,SQLITE_BUSY,SQLITE_ERROR,SQLITE_MISUSE sqlite3.h: raw layer, ABI-plain types; refine each type by its ABI class; the effect's `model` handler is each extern's model (research/ffi.md §4.4, research/foreign-effects.md)
const SQLITE_OK: i32 = 0;
const SQLITE_ROW: i32 = 100;
const SQLITE_DONE: i32 = 101;
const SQLITE_BUSY: i32 = 5;
const SQLITE_ERROR: i32 = 1;
const SQLITE_MISUSE: i32 = 21;
extern "C" fn sqlite3_open(filename: Ptr[foreign] u8, ppDb: Ptr[foreign] u8) -> i32 with { block } link "sqlite3_open";
extern "C" fn sqlite3_close(a0: Ptr[foreign] u8) -> i32 with { block } link "sqlite3_close";
extern "C" fn sqlite3_prepare_v2(db: Ptr[foreign] u8, zSql: Ptr[foreign] u8, nByte: i32, ppStmt: Ptr[foreign] u8, pzTail: Ptr[foreign] u8) -> i32 with { block } link "sqlite3_prepare_v2";
extern "C" fn sqlite3_bind_int64(a0: Ptr[foreign] u8, a1: i32, a2: i64) -> i32 with { block } link "sqlite3_bind_int64";
extern "C" fn sqlite3_bind_text(a0: Ptr[foreign] u8, a1: i32, a2: Ptr[foreign] u8, a3: i32, a4: Ptr[foreign] u8) -> i32 with { block } link "sqlite3_bind_text";
extern "C" fn sqlite3_step(a0: Ptr[foreign] u8) -> i32 with { block } link "sqlite3_step";
extern "C" fn sqlite3_column_int64(a0: Ptr[foreign] u8, iCol: i32) -> i64 with { block } link "sqlite3_column_int64";
extern "C" fn sqlite3_column_text(a0: Ptr[foreign] u8, iCol: i32) -> Ptr[foreign] u8 with { block } link "sqlite3_column_text";
extern "C" fn sqlite3_column_bytes(a0: Ptr[foreign] u8, iCol: i32) -> i32 with { block } link "sqlite3_column_bytes";
extern "C" fn sqlite3_finalize(pStmt: Ptr[foreign] u8) -> i32 with { block } link "sqlite3_finalize";
extern "C" fn sqlite3_errmsg(a0: Ptr[foreign] u8) -> Ptr[foreign] u8 with { block } link "sqlite3_errmsg";
