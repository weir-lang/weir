;; Scopes, definitions and references, for highlighting a name as what its binder declared.

[
  (function_item)
  (function_signature_item)
  (builtin_function_item)
  (clause)
  (closure_expression)
  (block)
  (match_arm)
  (for_expression)
  (comptime_for_expression)
  (par_expression)
  (if_expression)
  (while_expression)
] @local.scope

(parameter pattern: (identifier) @local.definition.variable.parameter)
(clause_parameter pattern: (identifier) @local.definition.variable.parameter)
(closure_parameter pattern: (identifier) @local.definition.variable.parameter)
(op_parameter name: (identifier) @local.definition.variable.parameter)
(row_atom name: (identifier) @local.definition.variable.parameter)
(type_parameter name: (identifier) @local.definition.type.parameter)

(let_declaration pattern: (identifier) @local.definition.variable)
(let_condition pattern: (identifier) @local.definition.variable)
(for_expression pattern: (identifier) @local.definition.variable)
(comptime_for_expression pattern: (identifier) @local.definition.variable)
(par_expression index: (identifier) @local.definition.variable)
(with_expression name: (identifier) @local.definition.variable)
(with_declaration name: (identifier) @local.definition.variable)
(segment_pattern name: (identifier) @local.definition.variable)
(rest_pattern name: (identifier) @local.definition.variable)
(tuple_pattern (identifier) @local.definition.variable)
(tuple_struct_pattern (identifier) @local.definition.variable)
(field_pattern pattern: (identifier) @local.definition.variable)
(field_pattern name: (field_identifier) @local.definition.variable)
(or_pattern (identifier) @local.definition.variable)
(match_arm pattern: (identifier) @local.definition.variable)

(identifier) @local.reference
