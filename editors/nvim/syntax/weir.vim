" Vim syntax file
" Language: Weir: Core W (`.w`) and the surface language (`.weir`)
" Grammar:  docs/syntax.md (Core W) and docs/surface.md (surface); src/syntax/ and src/surface/read/parse.rs with parse/ are the sources of truth

if exists('b:current_syntax')
  finish
endif

let s:cpo_save = &cpo
set cpo&vim

syn case match

" Comments. Specialised forms come after weirComment so they win where both start.
syn keyword weirTodo        contained TODO FIXME XXX NOTE
syn match   weirRule        contained "\<[RWS]-[A-Za-z][A-Za-z0-9-]*"
syn match   weirComment     "//.*$" contains=weirTodo,weirRule,@Spell
syn region  weirComment     start="/\*" end="\*/" contains=weirComment,weirTodo,@Spell
syn match   weirAnnotation  "//\~.*$" contains=weirRule,weirAnnotWord
syn match   weirAnnotWord   contained "\<\%(ERROR\|UNCHECKED\|violation\|ill-formed\)\>"
syn match   weirSurface     "//|.*$"
syn match   weirExpected    "//>.*$"
syn match   weirHeader      "\%^// corpus\.md .*$" contains=weirRule

syn match   weirAttribute   "#\[[^\]]*\]"

" A string literal may span lines (surface.md §2).
syn region  weirString      start=+"+ skip=+\\\\\|\\"+ end=+"+ contains=@Spell
" An interpolated literal `f"…{e}…"` (surface.md §2): text as a string, `{{` and `}}` its brace
" escapes, each hole's expression as code (nested braces balanced). The escapes are defined after
" the hole so they win where both start, and `\u{…}` opens no hole.
syn region  weirInterp      start=+\<f"+ skip=+\\\\\|\\"+ end=+"+ oneline contains=weirInterpHole,weirInterpBrace,weirInterpEscape,@Spell
syn region  weirInterpHole  matchgroup=weirInterpDelim start=+{+ end=+}+ contained oneline contains=TOP
syn region  weirInterpNest  start=+{+ end=+}+ contained containedin=weirInterpHole,weirInterpNest transparent oneline contains=TOP
" A hole's format specification (surface.md §2): a `:` that is not `::`, then to the hole's `}`.
syn match   weirInterpSpec  contained containedin=weirInterpHole +:\@<!:\%([^:{}"][^{}"]*\)\=\ze}+
syn match   weirInterpBrace contained "{{\|}}"
syn match   weirInterpEscape contained "\\u{\x\+}\|\\."
syn match   weirNumber      "\<\d[0-9_]*\%(\.\d[0-9_]*\)\=\%([eE][+-]\=\d[0-9_]*\)\=\%(u8\|u16\|u32\|u64\|usize\|i8\|i16\|i32\|i64\|isize\|f32\|f64\)\=\>"
syn match   weirNumber      "\<0\%(x[0-9A-Fa-f_]\+\|o[0-7_]\+\|b[01_]\+\)\%(u8\|u16\|u32\|u64\|usize\|i8\|i16\|i32\|i64\|isize\)\=\>"
syn match   weirByte        "\<b'\%([^\\']\|\\[nrt0\\'\"]\|\\x\x\x\)'"
" A byte string `b"…"` (surface.md §2) may span lines too; the escapes are skipped so `\"` stays inside.
syn region  weirByteString  start=+\<b"+ skip=+\\\\\|\\"+ end=+"+
syn keyword weirBoolean     true false
syn match   weirLabel       "'\h\w*"
" After `weirLabel`, so `'a'` is a character, not the label `'a` (the later match wins).
syn match   weirChar        "'\%([^\\'\n]\|\\[nrt0\\'\"]\|\\x\x\x\|\\u{\x\{1,6}}\)'"
syn match   weirHole        "?\@<!?\h\w*"

" Calls, performs and declarations. `ident.ident(` is always a perform: there are no methods.
syn match   weirType        "\<\u\w*\>"
syn match   weirCall        "\<\l\w*\ze\s*\%(<[^<>(){};]*>\)\=\s*\%(\[[^\]]*\]\s*\)\=("
syn match   weirCap         "\<\h\w*\ze\.\h\w*\s*("
syn match   weirOp          "\%(\<\h\w*\.\)\@<=\h\w*\ze\s*("
syn match   weirFnName      "\%(\<\%(fn\|op\)\s\+\)\@<=\h\w*"
" Core W's raw identifier `r#if`: a name, whatever the word.
syn match   weirRaw         "\<r#\h\w*"
" Built-in calls (src/syntax/builtin.rs `Builtin::all`'s names, tests/spec.rs `highlighters_agree`, plus `event`, `abort` and the reflection forms), not after a `.`; the raw ops (`RawOp`) are the `weirBuiltin` keywords below.
let s:builtins = [
      \ 'arena', 'tracked_arena', 'pool', 'alloc_ref', 'leak_ref', 'gen_new', 'gen_get', 'gen_set',
      \ 'gen_free', 'gen_live', 'rc', 'rc_clone', 'arc', 'arc_clone', 'queue', 'push', 'pop',
      \ 'drop_empty', 'migrate', 'replace', 'swap', 'unbox', 'coin', 'choice', 'disk_unsynced', 'disk_settle', 'disk_lose', 'task', 'event', 'abort',
      \ 'slots', 'slot_new', 'slot_park', 'slot_wake', 'slot_push_ready', 'slot_next', 'slot_take',
      \ 'slot_done', 'slot_parked', 'slot_take_parked', 'slot_drop', 'slot_submit', 'slot_reap',
      \ 'slot_cancel', 'slot_cancel_all', 'slot_inflight', 'slot_enabled', 'slot_reap_at',
      \ 'slot_fail_at', 'slot_short_at', 'slot_bytes_at', 'slot_label_at', 'slot_timed', 'slot_until_at', 'slot_end_at', 'slot_label', 'slot_kill',
      \ 'slot_killed', 'slot_group', 'slot_group_join', 'slot_group_close', 'slot_group_cancel',
      \ 'slot_group_cancelled', 'slot_joined_parked', 'slot_take_joined_parked', 'task_in',
      \ 'sys_run', 'sys_try', 'sys_run_in',
      \ 'op_recv', 'op_send', 'op_read_at', 'op_write_at', 'op_poll', 'op_accept', 'op_listen',
      \ 'op_connect', 'op_openat', 'op_close', 'op_timeout', 'op_now', 'op_cwd', 'op_preopen', 'op_mkdirat',
      \ 'op_removeat', 'op_renameat', 'op_size', 'op_list', 'op_getrandom', 'op_sync', 'op_realtime',
      \ 'op_statat', 'op_fstat', 'op_readlinkat', 'op_symlinkat', 'op_shutdown', 'op_sockname', 'op_park_timeout',
      \ 'op_linkat', 'op_set_size', 'op_lock', 'op_bind', 'op_send_to', 'op_recv_from',
      \ 'op_set_option', 'op_get_option', 'op_resolve', 'op_spawn', 'op_child_pipe', 'op_kill', 'op_search_path', 'op_find_program', 'op_signals',
      \ 'bytes_len', 'byte_at', 'byte_set', 'byte_get', 'byte_put', 'slice', 'slice_mut',
      \ 'str_len', 'str_byte', 'str_bytes', 'put_str', 'put_bytes', 'copy_bytes', 'load_be', 'load_le', 'store_be', 'store_le',
      \ 'str_load_be', 'str_load_le', 'bytes_align_offset', 'map_bytes',
      \ 'atomic', 'atomic_load', 'atomic_store', 'atomic_swap', 'fetch_add', 'fetch_sub',
      \ 'fetch_and', 'fetch_or', 'fetch_xor', 'fetch_max', 'fetch_min', 'compare_exchange',
      \ 'compare_exchange_weak', 'atomic_into_inner', 'fence', 'compiler_fence', 'mutex',
      \ 'add', 'sub', 'mul', 'div', 'rem', 'add_proved', 'sub_proved', 'div_proved', 'rem_proved',
      \ 'shl', 'shr', 'shl_proved', 'shr_proved', 'bit_and', 'bit_or', 'bit_xor', 'bit_not',
      \ 'unwrap', 'expect', 'panic_bounds', 'panic_detail', 'checked_add', 'checked_sub', 'checked_mul', 'checked_div',
      \ 'checked_rem',
      \ 'saturating_add', 'saturating_sub', 'saturating_mul', 'count_ones', 'leading_zeros',
      \ 'trailing_zeros', 'swap_bytes', 'rotate_left', 'rotate_right', 'mul_high', 'spin_loop',
      \ 'carryless_mul', 'prefetch', 'prefetch_write',
      \ 'select_unpredictable', 'from', 'try_from', 'wrap', 'sat',
      \ 'nearest', 'fadd', 'fsub', 'fmul', 'fdiv', 'frem', 'fneg', 'fabs', 'fsqrt', 'ffloor',
      \ 'fceil', 'ftrunc', 'fround', 'fmul_add', 'fmin', 'fmax', 'fis_nan', 'fto_bits', 'ffrom_bits',
      \ 'simd_splat', 'simd_lane', 'simd_with_lane', 'simd_eq', 'simd_lt', 'simd_le', 'simd_gt',
      \ 'simd_ge', 'simd_select', 'mask_any', 'mask_all', 'mask_bits', 'mask_first', 'mask_count',
      \ 'simd_reduce_add', 'simd_reduce_min', 'simd_reduce_max', 'simd_reduce_and',
      \ 'simd_reduce_or', 'simd_reduce_xor', 'simd_reverse', 'simd_load', 'simd_store',
      \ 'simd_lookup16', 'simd_from_array', 'simd_to_array', 'simd_bitcast',
      \ 'simd_madd', 'simd_saturating_madd',
      \ 'array_empty', 'array_repeat', 'array_get', 'array_replace', 'array_ref', 'array_mut', 'array_view',
      \ 'array_view_mut',
      \ 'variants', 'fields', 'type_name',
      \ ]
exe 'syn match weirBuiltin "\%(\.\)\@<!\<\%(' . join(s:builtins, '\|') . '\)\ze\s*\%(<[^<>(){};]*>\)\=\s*[[(]"'
unlet s:builtins

" Keywords
syn keyword weirItem        effect limit struct enum fn extern export static thread thread_local cold link handler trait impl type use as op drop finally cont for pub const canon comptime dyn test builtin inline
syn keyword weirConditional if else match
syn keyword weirRepeat      loop while
syn keyword weirStatement   let with requires ensures where uninit return break continue resume cancel destroy discard forget new shield within unsafe par in is on_abort wrapping move
syn keyword weirKind        tail fallible raise terminal linear once
syn keyword weirModifier    destruct copy fix affine shared strict cross region portable drops held keep names only except ground edges mut row reflect reserve
syn keyword weirModifier    any unpinned quiet local terminates movable migrates invariant out inside captures default align owned from model always never
syn keyword weirRegionName  heap home caller ct
syn keyword weirSelf        self Self
syn keyword weirBuiltinType Unit Int Bool Str Bytes Cont Queue Box Ref Ptr Mem Slice Gen Rc Arc Arena Tracked Pool Waker Fd Group Atomic Mutex Slots Simd Mask Array Fn FnMut
syn keyword weirBuiltinType char i8 i16 i32 i64 isize u8 u16 u32 u64 usize f32 f64
syn keyword weirConstant    Some None Ok Err Relaxed Acquire Release AcqRel SeqCst
syn keyword weirBuiltin     alloc_raw resize_raw realloc_raw ptr_offset ptr_align_offset ptr_tag ptr_tag_of ptr_null ptr_is_null ptr_from_addr ptr_addr ptr_cast fn_addr ptr_read ptr_write ptr_ref ptr_mut ptr_slice ptr_slice_mut slice_ptr ptr_copy ptr_move free_raw destroy_raw bytes_storage mem_ptr mem_into_ptr mem_from_ptr layout_of layout_array layout_new char_from_u32_unchecked size_of align_of

syn match   weirOperator    "\.\.=\=\|??\|[-+*]%\|->\|=>\|[=<>]=\|[<>!&*|^+=-]"

hi def link weirTodo        Todo
hi def link weirRule        Special
hi def link weirComment     Comment
hi def link weirAnnotation  PreProc
hi def link weirAnnotWord   PreProc
hi def link weirSurface     SpecialComment
hi def link weirExpected    SpecialComment
hi def link weirHeader      Title
hi def link weirAttribute   PreProc
hi def link weirString      String
hi def link weirNumber      Number
hi def link weirByte        Character
hi def link weirChar        Character
hi def link weirByteString  String
hi def link weirBoolean     Boolean
hi def link weirLabel       Label
hi def link weirInterp      String
hi def link weirInterpBrace SpecialChar
hi def link weirInterpEscape SpecialChar
hi def link weirInterpDelim Delimiter
hi def link weirInterpSpec  SpecialChar
hi def link weirHole        Todo
hi def link weirType        Type
hi def link weirCall        Function
hi def link weirCap         Identifier
hi def link weirOp          Function
hi def link weirFnName      Function
hi def link weirRaw         Identifier
hi def link weirBuiltin     Special
hi def link weirItem        Keyword
hi def link weirConditional Conditional
hi def link weirRepeat      Repeat
hi def link weirStatement   Statement
hi def link weirKind        StorageClass
hi def link weirModifier    StorageClass
hi def link weirRegionName  Special
hi def link weirSelf        Constant
hi def link weirBuiltinType Type
hi def link weirConstant    Constant
hi def link weirOperator    Operator

let b:current_syntax = 'weir'

let &cpo = s:cpo_save
unlet s:cpo_save
