;; Helix indent query: what opens a level, and what closes it.

[
  (block)
  (match_block)
  (field_declaration_list)
  (field_initializer_list)
  (enum_variant_list)
  (effect_body)
  (handler_body)
  (trait_body)
  (impl_body)
  (use_list)
  (effect_list)
  (parameters)
  (arguments)
  (type_parameters)
  (type_arguments)
  (array_expression)
  (tuple_expression)
  (handler_fields)
] @indent

[
  "}"
  "]"
  ")"
  ">"
] @outdent
