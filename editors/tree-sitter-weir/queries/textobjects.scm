;; Helix text objects: functions, types, parameters, comments and tests.

(function_item body: (_) @function.inside) @function.around
(function_signature_item) @function.around
(builtin_function_item) @function.around
(clause body: (_) @function.inside) @function.around
(extern_item body: (_) @function.inside) @function.around
(closure_expression body: (_) @function.inside) @function.around

(struct_item body: (_) @class.inside) @class.around
(enum_item body: (_) @class.inside) @class.around
(effect_item body: (_) @class.inside) @class.around
(handler_item body: (_) @class.inside) @class.around
(trait_item body: (_) @class.inside) @class.around
(impl_item body: (_) @class.inside) @class.around

(parameters ((_) @parameter.inside . ","? @parameter.around) @parameter.around)
(closure_parameters ((_) @parameter.inside . ","? @parameter.around) @parameter.around)
(type_parameters ((_) @parameter.inside . ","? @parameter.around) @parameter.around)
(type_arguments ((_) @parameter.inside . ","? @parameter.around) @parameter.around)
(arguments ((_) @parameter.inside . ","? @parameter.around) @parameter.around)
(handler_fields ((_) @parameter.inside . ","? @parameter.around) @parameter.around)

[
  (line_comment)
  (block_comment)
] @comment.inside
(line_comment)+ @comment.around
(doc_comment)+ @comment.around
(block_comment) @comment.around

(function_item
  (attribute_item (identifier) @_test (#eq? @_test "test"))
  body: (_) @test.inside) @test.around
