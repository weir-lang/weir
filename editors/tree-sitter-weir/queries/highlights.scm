;; Surface Weir highlights. Capture names are Helix's scopes (editors/helix/languages.toml wires
;; this grammar); other hosts fall back along the dotted prefix (`constant.numeric` → `constant`).
;; A later pattern overrides an earlier one on the same node (tree-sitter-highlight since 0.21,
;; Helix, Neovim, Zed), so general patterns come first and specific ones after.
;; Word lists follow editors/nvim/syntax/weir.vim (tests/spec.rs `highlighters_agree`).

; ---------------------------------------------------------------- operators and punctuation

[
  "=" "+=" "-=" "*=" "/=" "%=" "+%=" "-%=" "*%=" "+|=" "-|=" "*|="
  "&=" "|=" "^=" "<<=" ">>="
  "==" "!=" "<" "<=" ">" ">="
  "&&" "||" "!" "&" "|" "^" "<<" ">>"
  "+" "-" "*" "/" "%" "+%" "-%" "*%" "+|" "-|" "*|"
  ".." "..=" "->" "=>" "?" "??" "@"
] @operator

["(" ")" "[" "]" "{" "}"] @punctuation.bracket
["," ";" ":" "::" "."] @punctuation.delimiter

; ---------------------------------------------------------------- names

((identifier) @constructor (#match? @constructor "^[A-Z]"))
((identifier) @constant (#match? @constant "^[A-Z][A-Z0-9_]+$"))
((identifier) @constant.builtin
  (#any-of? @constant.builtin
    "Some" "None" "Ok" "Err" "Relaxed" "Acquire" "Release" "AcqRel" "SeqCst"))
((identifier) @variable.builtin
  (#any-of? @variable.builtin "heap" "home" "caller" "ct"))
((identifier) @type.builtin (#eq? @type.builtin "Self"))
(self) @variable.builtin
"_" @variable.builtin
(edge) @constant.builtin
(ground_atom) @constant.builtin
(field_identifier) @variable.other.member

((scoped_identifier path: (identifier) @namespace) (#match? @namespace "^[a-z]"))
((scoped_type_identifier path: (identifier) @namespace) (#match? @namespace "^[a-z]"))
(scoped_use_list path: (identifier) @namespace)
(use_declaration (scoped_identifier path: (identifier) @namespace))

; ---------------------------------------------------------------- types

(type_identifier) @type
((type_identifier) @type.builtin
  (#any-of? @type.builtin
    "Unit" "Int" "Bool" "Str" "Bytes" "Cont" "Queue" "Box" "Ref" "Ptr" "Mem" "Slice" "Gen" "Rc"
    "Arc" "Arena" "Tracked" "Pool" "Waker" "Fd" "Group" "Atomic" "Mutex" "Slots" "Simd" "Mask" "Array"
    "char" "i8" "i16" "i32" "i64" "isize" "u8" "u16" "u32" "u64" "usize" "f32" "f64"))
["Fn" "FnMut"] @type.builtin
(never_type "!" @type.builtin)
(unit_type ["(" ")"] @type.builtin)

(row_atom effect: (identifier) @type)
(row_atom effect: (scoped_identifier name: (identifier) @type))
(forward_clause capability: (identifier) @type)
(forward_clause capability: (scoped_identifier name: (identifier) @type))
(effect_list (identifier) @type)
(effect_list (scoped_identifier name: (identifier) @type))
(handler_item effect: (identifier) @type)
(handler_item effect: (scoped_identifier name: (identifier) @type))
(effect_item parent: (identifier) @type)
(effect_item parent: (scoped_identifier name: (identifier) @type))
(with_expression handler: (identifier) @type (#match? @type "^[A-Z]"))
(with_expression handler: (scoped_identifier name: (identifier) @type))
(with_expression handler: (generic_function function: (identifier) @type))
(with_declaration handler: (identifier) @type (#match? @type "^[A-Z]"))
(with_declaration handler: (scoped_identifier name: (identifier) @type))
(with_declaration handler: (generic_function function: (identifier) @type))

; ---------------------------------------------------------------- definitions and calls

(parameter pattern: (identifier) @variable.parameter)
(op_parameter name: (identifier) @variable.parameter)
(clause_parameter pattern: (identifier) @variable.parameter)
(closure_parameter pattern: (identifier) @variable.parameter)
(row_atom name: (identifier) @variable.parameter)
(type_parameter name: (identifier) @type.parameter)
(for_regions (identifier) @type.parameter)
(enum_variant name: (identifier) @type.enum.variant)

(call_expression function: (identifier) @function)
(call_expression function: (scoped_identifier name: (identifier) @function))
(call_expression function: (generic_function function: (identifier) @function))
(call_expression
  function: (generic_function function: (scoped_identifier name: (identifier) @function)))
(method_call_expression method: (field_identifier) @function.method)
(cap_argument ["alloc" "free"] @function.method)

(function_item name: (identifier) @function)
(function_signature_item name: (identifier) @function)
(builtin_function_item name: (identifier) @function)
(extern_item name: (identifier) @function)
(static_item name: (identifier) @constant)
(op_declaration name: (identifier) @function)
(clause name: (identifier) @function)

(call_expression
  function: (identifier) @function.builtin
  (#any-of? @function.builtin
    "arena" "tracked_arena" "pool" "alloc_ref" "leak_ref" "gen_new" "gen_get" "gen_set"
    "gen_free" "gen_live" "rc" "rc_clone" "arc" "arc_clone" "queue" "push" "pop" "drop_empty"
    "migrate" "replace" "swap" "unbox" "coin" "choice" "disk_unsynced"
    "disk_settle" "disk_lose" "task" "event" "abort" "slots" "slot_new"
    "slot_park" "slot_wake" "slot_push_ready" "slot_next" "slot_take" "slot_done" "slot_parked"
    "slot_take_parked" "slot_drop" "slot_submit" "slot_reap" "slot_cancel" "slot_cancel_all"
    "slot_inflight" "slot_enabled" "slot_reap_at" "slot_fail_at" "slot_short_at"
    "slot_bytes_at" "slot_label_at" "slot_timed" "slot_until_at" "slot_end_at" "slot_label" "slot_kill" "slot_killed" "sys_run" "sys_try" "sys_run_in"
    "slot_group" "slot_group_join" "slot_group_close" "slot_group_cancel" "slot_group_cancelled"
    "slot_joined_parked" "slot_take_joined_parked" "task_in"
    "op_recv" "op_send" "op_read_at" "op_write_at" "op_poll" "op_accept" "op_listen"
    "op_connect" "op_openat" "op_close" "op_timeout" "op_now" "op_cwd" "op_preopen"
    "op_mkdirat" "op_removeat" "op_renameat" "op_size" "op_list" "op_getrandom" "op_sync" "op_realtime"
    "op_statat" "op_fstat" "op_readlinkat" "op_symlinkat" "op_shutdown" "op_sockname" "op_park_timeout"
    "op_linkat" "op_set_size" "op_lock" "op_bind" "op_send_to" "op_recv_from"
    "op_set_option" "op_get_option" "op_resolve" "op_spawn" "op_child_pipe" "op_kill" "op_search_path" "op_find_program" "op_signals"
    "bytes_len" "byte_at" "byte_set" "byte_get" "byte_put" "slice" "slice_mut"
    "str_len" "str_byte" "str_bytes" "put_str" "put_bytes" "copy_bytes" "bytes_align_offset" "map_bytes" "load_be" "load_le"
    "store_be" "store_le" "str_load_be" "str_load_le" "atomic" "atomic_load" "atomic_store"
    "atomic_swap" "fetch_add" "fetch_sub" "fetch_and" "fetch_or" "fetch_xor" "fetch_max"
    "fetch_min" "compare_exchange" "compare_exchange_weak" "atomic_into_inner" "fence"
    "compiler_fence" "mutex" "add" "sub" "mul" "div" "rem" "add_proved" "sub_proved"
    "div_proved" "rem_proved" "shl" "shr" "shl_proved" "shr_proved" "bit_and" "bit_or"
    "bit_xor" "bit_not" "unwrap" "expect" "panic_bounds" "panic_detail" "checked_add"
    "checked_sub" "checked_mul" "checked_div" "checked_rem" "saturating_add" "saturating_sub"
    "saturating_mul" "count_ones" "leading_zeros" "trailing_zeros" "swap_bytes" "rotate_left"
    "rotate_right" "mul_high" "spin_loop" "select_unpredictable" "from" "try_from" "wrap" "sat"
    "carryless_mul" "prefetch" "prefetch_write"
    "nearest" "fadd" "fsub" "fmul" "fdiv" "frem" "fneg" "fabs" "fsqrt" "ffloor" "fceil"
    "ftrunc" "fround" "fmul_add" "fmin" "fmax" "fis_nan" "fto_bits" "ffrom_bits" "simd_splat"
    "simd_lane" "simd_with_lane" "simd_eq" "simd_lt" "simd_le" "simd_gt" "simd_ge"
    "simd_select" "mask_any" "mask_all" "mask_bits" "mask_first" "mask_count" "simd_reduce_add"
    "simd_reduce_min" "simd_reduce_max" "simd_reduce_and" "simd_reduce_or" "simd_reduce_xor"
    "simd_reverse" "simd_load" "simd_store" "array_empty" "array_repeat" "array_get" "array_replace"
    "simd_lookup16" "simd_from_array" "simd_to_array" "simd_bitcast" "simd_madd"
    "simd_saturating_madd"
    "array_ref" "array_mut" "array_view" "array_view_mut" "variants" "fields" "type_name"
    "alloc_raw" "resize_raw" "realloc_raw" "ptr_offset" "ptr_align_offset" "ptr_tag"
    "ptr_tag_of" "ptr_null" "ptr_is_null" "ptr_from_addr" "ptr_addr" "ptr_cast" "fn_addr" "ptr_read" "ptr_write" "ptr_ref" "ptr_mut"
    "ptr_slice" "ptr_slice_mut" "slice_ptr" "ptr_copy"
    "ptr_move" "free_raw" "destroy_raw" "bytes_storage" "mem_ptr" "mem_into_ptr" "mem_from_ptr"
    "layout_of" "layout_array" "layout_new" "char_from_u32_unchecked" "size_of" "align_of"))
(call_expression
  function: (generic_function function: (identifier) @function.builtin)
  (#any-of? @function.builtin
    "arena" "tracked_arena" "pool" "alloc_ref" "leak_ref" "gen_new" "gen_get" "gen_set"
    "gen_free" "gen_live" "rc" "rc_clone" "arc" "arc_clone" "queue" "push" "pop" "drop_empty"
    "migrate" "replace" "swap" "unbox" "coin" "choice" "disk_unsynced"
    "disk_settle" "disk_lose" "task" "event" "abort" "slots" "slot_new"
    "slot_park" "slot_wake" "slot_push_ready" "slot_next" "slot_take" "slot_done" "slot_parked"
    "slot_take_parked" "slot_drop" "slot_submit" "slot_reap" "slot_cancel" "slot_cancel_all"
    "slot_inflight" "slot_enabled" "slot_reap_at" "slot_fail_at" "slot_short_at"
    "slot_bytes_at" "slot_label_at" "slot_timed" "slot_until_at" "slot_end_at" "slot_label" "slot_kill" "slot_killed" "sys_run" "sys_try" "sys_run_in"
    "slot_group" "slot_group_join" "slot_group_close" "slot_group_cancel" "slot_group_cancelled"
    "slot_joined_parked" "slot_take_joined_parked" "task_in"
    "op_recv" "op_send" "op_read_at" "op_write_at" "op_poll" "op_accept" "op_listen"
    "op_connect" "op_openat" "op_close" "op_timeout" "op_now" "op_cwd" "op_preopen"
    "op_mkdirat" "op_removeat" "op_renameat" "op_size" "op_list" "op_getrandom" "op_sync" "op_realtime"
    "op_statat" "op_fstat" "op_readlinkat" "op_symlinkat" "op_shutdown" "op_sockname" "op_park_timeout"
    "op_linkat" "op_set_size" "op_lock" "op_bind" "op_send_to" "op_recv_from"
    "op_set_option" "op_get_option" "op_resolve" "op_spawn" "op_child_pipe" "op_kill" "op_search_path" "op_find_program" "op_signals"
    "bytes_len" "byte_at" "byte_set" "byte_get" "byte_put" "slice" "slice_mut"
    "str_len" "str_byte" "str_bytes" "put_str" "put_bytes" "copy_bytes" "bytes_align_offset" "map_bytes" "load_be" "load_le"
    "store_be" "store_le" "str_load_be" "str_load_le" "atomic" "atomic_load" "atomic_store"
    "atomic_swap" "fetch_add" "fetch_sub" "fetch_and" "fetch_or" "fetch_xor" "fetch_max"
    "fetch_min" "compare_exchange" "compare_exchange_weak" "atomic_into_inner" "fence"
    "compiler_fence" "mutex" "add" "sub" "mul" "div" "rem" "add_proved" "sub_proved"
    "div_proved" "rem_proved" "shl" "shr" "shl_proved" "shr_proved" "bit_and" "bit_or"
    "bit_xor" "bit_not" "unwrap" "expect" "panic_bounds" "panic_detail" "checked_add"
    "checked_sub" "checked_mul" "checked_div" "checked_rem" "saturating_add" "saturating_sub"
    "saturating_mul" "count_ones" "leading_zeros" "trailing_zeros" "swap_bytes" "rotate_left"
    "rotate_right" "mul_high" "spin_loop" "select_unpredictable" "from" "try_from" "wrap" "sat"
    "carryless_mul" "prefetch" "prefetch_write"
    "nearest" "fadd" "fsub" "fmul" "fdiv" "frem" "fneg" "fabs" "fsqrt" "ffloor" "fceil"
    "ftrunc" "fround" "fmul_add" "fmin" "fmax" "fis_nan" "fto_bits" "ffrom_bits" "simd_splat"
    "simd_lane" "simd_with_lane" "simd_eq" "simd_lt" "simd_le" "simd_gt" "simd_ge"
    "simd_select" "mask_any" "mask_all" "mask_bits" "mask_first" "mask_count" "simd_reduce_add"
    "simd_reduce_min" "simd_reduce_max" "simd_reduce_and" "simd_reduce_or" "simd_reduce_xor"
    "simd_reverse" "simd_load" "simd_store" "array_empty" "array_repeat" "array_get" "array_replace"
    "simd_lookup16" "simd_from_array" "simd_to_array" "simd_bitcast" "simd_madd"
    "simd_saturating_madd"
    "array_ref" "array_mut" "array_view" "array_view_mut" "variants" "fields" "type_name"
    "alloc_raw" "resize_raw" "realloc_raw" "ptr_offset" "ptr_align_offset" "ptr_tag"
    "ptr_tag_of" "ptr_null" "ptr_is_null" "ptr_from_addr" "ptr_addr" "ptr_cast" "fn_addr" "ptr_read" "ptr_write" "ptr_ref" "ptr_mut"
    "ptr_slice" "ptr_slice_mut" "slice_ptr" "ptr_copy"
    "ptr_move" "free_raw" "destroy_raw" "bytes_storage" "mem_ptr" "mem_into_ptr" "mem_from_ptr"
    "layout_of" "layout_array" "layout_new" "char_from_u32_unchecked" "size_of" "align_of"))
(field_domain ["variants" "fields"] @function.builtin)

; A call of an uppercase name builds a variant.
(call_expression function: (identifier) @constructor (#match? @constructor "^[A-Z]"))
(call_expression
  function: (scoped_identifier name: (identifier) @constructor)
  (#match? @constructor "^[A-Z]"))
(call_expression
  function: (identifier) @constant.builtin
  (#any-of? @constant.builtin "Some" "Ok" "Err"))

(attribute_item ["#" "[" "]"] @attribute)
(attribute_item (identifier) @attribute)

; ---------------------------------------------------------------- keywords

[
  "if"
  "else"
  "match"
] @keyword.control.conditional

[
  "loop"
  "while"
  "for"
  "in"
] @keyword.control.repeat

(membership_expression "in" @keyword.operator)
(pattern_test_expression "is" @keyword.operator)

[
  "return"
  "break"
  "continue"
  "resume"
  "cancel"
] @keyword.control.return

[
  "use"
  "as"
] @keyword.control.import

"fn" @keyword.function

[
  "effect"
  "limit"
  "struct"
  "enum"
  "handler"
  "trait"
  "impl"
  "type"
] @keyword.storage.type

[
  "const"
  "extern"
  "export"
  "static"
  "link"
  "let"
  "drop"
  "finally"
] @keyword.storage

[
  "held"
  "keep"
  "default"
  "drops"
  "reflect"
  "reserve"
  "row"
  "inside"
  "align"
  "names"
  "any"
  "only"
  "except"
  "ground"
  "edges"
  "portable"
  "terminates"
  "invariant"
  "requires"
  "ensures"
  "where"
  "from"
] @keyword.storage.modifier

(visibility_modifier) @keyword.storage.modifier
(mutable_specifier) @keyword.storage.modifier
(out_reference) @keyword.storage.modifier
(control_kind) @keyword.storage.modifier
(bound_attribute) @keyword.storage.modifier
(type_attribute) @keyword.storage.modifier
(handler_attribute) @keyword.storage.modifier
(effect_bound) @keyword.storage.modifier

[
  "with"
  "cont"
  "dyn"
  "move"
  "comptime"
  "new"
  "unsafe"
  "shield"
  "within"
  "wrapping"
  "par"
  "on_abort"
  "destroy"
  "forget"
  "discard"
] @keyword

; ---------------------------------------------------------------- literals and comments

(integer_literal) @constant.numeric.integer
(float_literal) @constant.numeric.float
(boolean_literal) @constant.builtin.boolean
(char_literal) @constant.character
(byte_literal) @constant.character
(string_literal) @string
(byte_string_literal) @string
(interpolated_string) @string
(interpolation ["{" "}"] @punctuation.special)
(format_spec) @string.special
(escape_sequence) @constant.character.escape
(label) @label
(hole) @special

(line_comment) @comment.line
(block_comment) @comment.block
(doc_comment) @comment.line.documentation
