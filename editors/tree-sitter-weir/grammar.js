/**
 * @file Tree-sitter grammar for surface Weir (`.weir`).
 * @license MIT OR Apache-2.0
 *
 * The reference parser is src/surface/read/parse.rs with parse/; docs/surface.md §2–§5 is its grammar. Keywords
 * are contextual there, and here too: tree-sitter makes a word a keyword only in a state where
 * the keyword is valid (`word: $ => $.identifier`). Keep the keyword lists in sync with
 * editors/nvim/syntax/weir.vim and playground/web/highlight.js (tests/spec.rs checks it).
 */

/// <reference types="tree-sitter-cli/dsl" />
// @ts-check

// Higher binds tighter (surface.md §5 `expr` .. `postfix`).
const PREC = {
  closure: -1,
  on_abort: 1,
  range: 2,
  coalesce: 3,
  or: 4,
  and: 5,
  compare: 6,
  bitor: 7,
  bitxor: 8,
  bitand: 9,
  shift: 10,
  additive: 11,
  multiplicative: 12,
  unary: 13,
  // A block-like expression starting a statement ends it before a binary operator (parse.rs
  // `blocklike_stmt_expr`), but postfix forms still continue it.
  block_statement: 14,
  postfix: 15,
};

const CONTROL_KINDS = ['tail', 'fallible', 'raise', 'terminal', 'linear', 'once'];
const DESTRUCTION = ['forget', 'destruct', 'linear'];
// Core W's bound attributes and opt-ins (src/syntax/ast.rs `BoundAttr`, `BoundOptIn`).
const BOUND_WORDS = [
  'any', 'unpinned', 'quiet', 'local', 'terminates', 'movable', 'forget', 'shared', 'portable',
  'migrates', 'cross',
];
const POLICY_ATTRS = ['shared', 'portable', 'any', 'migrates', 'local', 'cross'];
const TYPE_ATTRS = ['forget', 'destruct', 'linear', 'fix', 'affine', 'copy'];
const HANDLER_ATTRS = ['shared', 'strict', 'cross', 'fix', 'destruct', 'link', 'model'];

/**
 * `rule` separated by `sep`, at least once, an optional trailing `sep`.
 * @param {RuleOrLiteral} rule
 * @param {RuleOrLiteral} sep
 */
function sepTrailing1(rule, sep) {
  return seq(rule, repeat(seq(sep, rule)), optional(sep));
}

/**
 * `rule` separated by `sep`, at least once, no trailing `sep`.
 * @param {RuleOrLiteral} rule
 * @param {RuleOrLiteral} sep
 */
function sep1(rule, sep) {
  return seq(rule, repeat(seq(sep, rule)));
}

/**
 * Zero or more comma-separated `rule`s, an optional trailing comma (parse.rs `comma_list`).
 * @param {RuleOrLiteral} rule
 */
function commaSep(rule) {
  return optional(sepTrailing1(rule, ','));
}

// The types that end in a type (`&T`, a `fn` type's and a `dyn Fn`'s result), written once for
// `_type` and once for a closure literal's return type (`_closure_return_type`), whose trailing
// `fn` types take no `within`.

/**
 * `&[{…}] [mut] T`, `T` being `inner`.
 * @param {GrammarSymbols<string>} $
 * @param {RuleOrLiteral} inner
 */
function referenceType($, inner) {
  return seq('&', optional($.origin_list), optional($.mutable_specifier), field('type', inner));
}

/**
 * `fn(…) [-> R] [within B] [portable] [with …]`, `R` being `result`; with `limited` false, no
 * `within` slot.
 * @param {GrammarSymbols<string>} $
 * @param {RuleOrLiteral} result
 * @param {boolean} limited
 */
function functionType($, result, limited) {
  return prec.right(seq(
    optional($.for_regions),
    'fn',
    '(',
    commaSep($._type),
    ')',
    optional(seq('->', field('return_type', result))),
    // The limit slot precedes the type's own `portable`, and both precede the row: a `within`
    // after the row is an enclosing `fn` type's, and a `portable` after it is the last atom's.
    ...(limited ? [optional($.within_clause)] : []),
    optional('portable'),
    optional(alias($.type_row, $.row)),
  ));
}

/**
 * `dyn Fn(…) [-> R] [with …] [+ &]`, `R` being `result`.
 * @param {GrammarSymbols<string>} $
 * @param {RuleOrLiteral} result
 */
function dynType($, result) {
  return prec.right(seq(
    'dyn',
    choice('Fn', 'FnMut'),
    '(',
    commaSep($._type),
    ')',
    optional(seq('->', field('return_type', result))),
    optional(alias($.type_row, $.row)),
    // `+ &`: the box may hold borrows (R-Dyn clause 3).
    optional(seq('+', '&')),
  ));
}

module.exports = grammar({
  name: 'weir',

  word: $ => $.identifier,

  extras: $ => [/\s/, $.line_comment, $.doc_comment, $.block_comment],

  externals: $ => [
    $.string_content,
    $.interpolated_content,
    $.block_comment,
    $.out_reference,
    $._error_sentinel,
  ],

  supertypes: $ => [$._expression, $._type, $._pattern, $._item],

  inline: $ => [$._path],

  // What parse.rs decides by looking past the next token, GLR decides by trying both.
  conflicts: $ => [
    // `|x| with A { … }`: a closure's row, or a `with` as its body.
    [$.row_atom, $._with_head],
    // A row atom's `{op: kind}` bound, or the body block after the row.
    [$.row_atom],
    // `if x == S { … }`: a struct literal, or `S` and the body (parse.rs `allow_struct_lit`).
    [$._expression, $._struct_name],
    // `a < b && …` in a fact clause: a fact and the next, or `&&` of two comparisons (parse.rs
    // `fact_term` reads at `+`'s precedence).
    [$.fact, $.binary_expression],
    [$.fact, $._expression],
    // In the last lockstep clause, the block after `..` can also start a range end.
    [$._blocklike_expression, $.for_expression],
    // `ensures a, b,`: another fact follows the comma, or the clause ends in it.
    [$.ensures_clause],
    // `ensures V(…) =>`: a guard's pattern, or a call in a fact term until `=>` (parse.rs
    // `at_guard` looks past the `)`).
    [$._struct_name, $.struct_pattern],
    // `ensures a < b, {`: the body, or a fact that starts with a block.
    [$.ensures_clause],
    // `if x is S { … }`: a struct pattern, or `S` and the body (parse.rs `bare_pattern`).
    [$._pattern_alt, $.struct_pattern],
    [$._expression, $._pattern_alt],
    [$.arguments, $.tuple_struct_pattern],
    [$._literal, $.negative_literal],
    [$.unit_expression, $.tuple_pattern],
    [$.array_expression, $.array_pattern],
    [$._expression, $.reflect_expression, $._pattern_alt, $.reflect_pattern],
    [$._literal, $._pattern_alt],
    // `[v] { [f]: e }`, or the list `[v]`.
    [$._expression, $.reflect_expression],
    // `[v](p)`, or the array pattern `[v]`.
    [$._pattern_alt, $.reflect_pattern],
    // `f[c](x)` passes capability `c`; `f[c]` indexes (parse.rs `bracket_is_caps`).
    [$._expression, $.call_expression],
    // `impl Name<T: B> Trait for X`, or `impl Trait<T> for X`.
    [$.impl_name, $._type_path],
    // `f: fn() with A, B, g: T`: a `fn` type's row goes on after a comma, or the list holding
    // the type does (parse.rs `type_row`).
    [$.type_row],
    // `[T; N]`: a `const` path as the length, or an expression written in place (parse.rs
    // `ty_inner` takes the path when `]` follows it).
    [$.array_type, $._expression],
    [$.array_type, $._literal],
    // `dyn[c](x)` calls a local `dyn` with a capability; `dyn[0]` indexes it.
    [$._contextual_identifier, $._contextual_callee],
  ],

  rules: {
    source_file: $ => seq(repeat($.use_declaration), repeat($._item)),

    // ---------------------------------------------------------------- lexical

    identifier: _ => /[A-Za-z_][A-Za-z0-9_]*/,

    // `//` not followed by `/` or `!`, or `////…`: the forms `doc_comment` leaves.
    line_comment: _ => token(choice(
      seq('//', /[^/!\n][^\n]*/),
      '//',
      seq('////', /[^\n]*/),
    )),

    // `///` (not `////`) documents the member after it, `//!` the module (surface.md §15).
    doc_comment: _ => token(choice(
      seq('///', /[^/\n][^\n]*/),
      '///',
      seq('//!', /[^\n]*/),
    )),

    integer_literal: _ => token(seq(
      choice(
        /[0-9][0-9_]*/,
        /0x[0-9A-Fa-f_]+/,
        /0o[0-9_]+/,
        /0b[0-9_]+/,
      ),
      optional(/[iu](8|16|32|64|128|size)/),
    )),

    // A fraction, an exponent or a float suffix makes a float (syntax.md "Lexical"); `1.` is
    // the integer `1` and a `.`.
    float_literal: _ => token(choice(
      seq(
        /[0-9][0-9_]*/,
        choice(
          seq(/\.[0-9][0-9_]*/, optional(/[eE][+-]?[0-9][0-9_]*/)),
          /[eE][+-]?[0-9][0-9_]*/,
        ),
        optional(/f32|f64/),
      ),
      seq(/[0-9][0-9_]*/, /f32|f64/),
    )),

    escape_sequence: _ => token.immediate(
      /\\(x[0-9A-Fa-f]{2}|u\{[0-9A-Fa-f]{1,6}\}|[nrt0\\'"])/,
    ),

    char_literal: _ => token(seq(
      '\'',
      choice(
        /[^'\\\n]/,
        /\\(x[0-9A-Fa-f]{2}|u\{[0-9A-Fa-f]{1,6}\}|[nrt0\\'"])/,
      ),
      '\'',
    )),

    // `b'c'`: an integer literal, the byte's value.
    byte_literal: _ => token(seq(
      'b\'',
      choice(/[^'\\\n]/, /\\(x[0-9A-Fa-f]{2}|[nrt0\\'"])/),
      '\'',
    )),

    string_literal: $ => seq(
      '"',
      repeat(choice($.string_content, $.escape_sequence)),
      token.immediate('"'),
    ),

    byte_string_literal: $ => seq(
      'b"',
      repeat(choice($.string_content, $.escape_sequence)),
      token.immediate('"'),
    ),

    // `f"…{e}…"`: text, escapes and `{{`/`}}` (the scanner's content) between holes.
    interpolated_string: $ => seq(
      'f"',
      repeat(choice($.interpolated_content, $.escape_sequence, $.interpolation)),
      token.immediate('"'),
    ),

    // A hole's expression, then its format specification (surface.md §2): a `:` that is not
    // `::` and the text up to the `}`; `weir` checks that text is Rust's `format_spec`.
    interpolation: $ => seq('{', $._expression, optional($.format_spec), '}'),

    format_spec: _ => token(/:([^:{}"\n][^{}"\n]*)?/),

    label: _ => /'[A-Za-z_][A-Za-z0-9_]*/,

    // `?name`: a typed hole, one token.
    hole: _ => /\?[A-Za-z_][A-Za-z0-9_]*/,

    boolean_literal: _ => choice('true', 'false'),

    self: _ => 'self',

    _literal: $ => choice(
      $.integer_literal,
      $.float_literal,
      $.char_literal,
      $.byte_literal,
      $.string_literal,
      $.byte_string_literal,
      $.boolean_literal,
    ),

    // ---------------------------------------------------------------- items

    use_declaration: $ => seq(
      // Refused by weir (S-Inline), parsed so its case parses here.
      repeat($.attribute_item),
      'use',
      choice(
        seq(
          field('path', choice($.identifier, $.scoped_identifier)),
          optional(seq('as', field('alias', $.identifier))),
        ),
        field('path', $.scoped_use_list),
      ),
      ';',
    ),

    scoped_use_list: $ => seq(
      field('path', $._path),
      '::',
      field('list', $.use_list),
    ),

    use_list: $ => seq('{', commaSep(choice($.identifier, $.use_as_clause)), '}'),

    // `name as alias` in a `use` list.
    use_as_clause: $ => seq(field('name', $.identifier), 'as', field('alias', $.identifier)),

    _item: $ => choice(
      $.effect_item,
      $.limit_item,
      $.row_item,
      $.struct_item,
      $.enum_item,
      $.function_item,
      $.extern_item,
      $.export_item,
      $.static_item,
      $.handler_item,
      $.trait_item,
      $.impl_item,
      $.const_item,
      $.builtin_type_item,
      $.builtin_function_item,
    ),

    // `#[test]`, `#[builtin]`, `#[on_abort = f]`, `#[inline]`, `#[inline(always)]`,
    // `#[inline(never)]`, `#[thread_local]`, several an item or member (surface.md §3); weir's S-Inline judges a
    // hint's place and argument, so any word parses here.
    attribute_item: $ => seq(
      '#',
      '[',
      choice(
        alias('test', $.identifier),
        alias('builtin', $.identifier),
        alias('thread_local', $.identifier),
        alias('cold', $.identifier),
        seq(alias('on_abort', $.identifier), '=', field('value', $.identifier)),
        seq(
          alias('inline', $.identifier),
          optional(seq('(', field('argument', $.identifier), ')')),
        ),
      ),
      ']',
    ),

    // `#[builtin] pub type Rc<T>;`: a built-in or prelude type's declaration in std (surface.md
    // §3 "Built-in declarations").
    builtin_type_item: $ => seq(
      repeat1($.attribute_item),
      $.visibility_modifier,
      'type',
      field('name', alias($.identifier, $.type_identifier)),
      optional(field('type_parameters', $.type_parameters)),
      ';',
    ),

    visibility_modifier: _ => 'pub',

    effect_item: $ => seq(
      repeat($.attribute_item),
      optional($.visibility_modifier),
      'effect',
      field('name', alias($.identifier, $.type_identifier)),
      optional(field('type_parameters', $.type_parameters)),
      optional(seq(':', sep1(field('parent', $._path), '+'))),
      optional($.effect_default),
      field('body', $.effect_body),
    ),

    effect_default: $ => seq('default', repeat1(alias(choice(...POLICY_ATTRS), $.bound_attribute))),

    effect_body: $ => seq('{', repeat($.op_declaration), '}'),

    control_kind: _ => choice(...CONTROL_KINDS),

    op_declaration: $ => seq(
      repeat($.attribute_item),
      optional(field('kind', $.control_kind)),
      'fn',
      field('name', $.identifier),
      '(',
      commaSep($.op_parameter),
      ')',
      optional(seq('->', field('return_type', $._type))),
      optional($.ensures_clause),
      ';',
    ),

    op_parameter: $ => seq(
      field('name', $.identifier),
      ':',
      optional(choice(
        field('modifier', choice('held', 'keep')),
        // `held(g)`: the task joins the group of the op's parameter `g: &Group`.
        prec(1, seq(field('modifier', 'held'), '(', field('group', $.identifier), ')')),
      )),
      field('type', $._type),
    ),

    limit_item: $ => seq(
      repeat($.attribute_item),
      optional($.visibility_modifier),
      'limit',
      field('name', $.identifier),
      '=',
      $.bound_expression,
      ';',
    ),

    // `row Device = Alloc, Bells;`: a name for a row's atoms (surface.md §3 "Named rows").
    row_item: $ => seq(
      repeat($.attribute_item),
      optional($.visibility_modifier),
      'row',
      field('name', alias($.identifier, $.type_identifier)),
      '=',
      sepTrailing1($.row_atom, ','),
      ';',
    ),

    // `within B`: a function's limit, before its row. Drop glue, a handler and a trait method
    // parse one too, which lowering refuses with the site's message (parse/item.rs `opt_row`).
    within_clause: $ => seq('within', $.bound_expression),

    // `BTERM (+ BTERM)*`: a `limit` item's name or written components, in this order.
    bound_expression: $ => prec.right(sep1(choice($._path, $.bound_components), '+')),

    bound_components: $ => choice(
      seq($.bound_names, optional($.bound_ground), optional($.bound_edges)),
      seq($.bound_ground, optional($.bound_edges)),
      $.bound_edges,
    ),

    bound_names: $ => seq('names', choice('any', seq(choice('only', 'except'), $.effect_list))),

    // The atoms (`heap`, `block`, `io`, `halt`, `thread`, `diverge`, `foreign`) are checked by
    // parse.rs; here any word, so they stay out of the highlighters' keyword lists.
    bound_ground: $ => seq(
      'ground',
      optional('except'),
      '{',
      commaSep(alias($.identifier, $.ground_atom)),
      '}',
    ),

    bound_edges: $ => seq('edges', '{', commaSep(alias(choice('A', 'S'), $.edge)), '}'),

    effect_list: $ => seq('{', commaSep($._path), '}'),

    const_item: $ => seq(
      repeat($.attribute_item),
      optional($.visibility_modifier),
      'const',
      field('name', $.identifier),
      ':',
      field('type', $._type),
      optional(seq('=', field('value', $._expression))),
      ';',
    ),

    struct_item: $ => seq(
      repeat($.attribute_item),
      optional($.visibility_modifier),
      optional($._exported),
      'struct',
      field('name', alias($.identifier, $.type_identifier)),
      optional(field('type_parameters', $.type_parameters)),
      choice(
        seq(
          optional($.type_attributes),
          optional($.invariant_clause),
          field('body', $.field_declaration_list),
          optional($.drop_glue),
        ),
        // `struct N(pub A, B): copy;`: a tuple struct, its attributes after its fields.
        seq(
          field('body', $.ordered_field_declaration_list),
          optional($.type_attributes),
          choice(';', $.drop_glue),
        ),
      ),
    ),

    ordered_field_declaration_list: $ => seq('(', sepTrailing1($.ordered_field_declaration, ','), ')'),

    ordered_field_declaration: $ => seq(optional($.visibility_modifier), field('type', $._type)),

    type_attributes: $ => seq(':', repeat1(choice(
      alias(choice(...TYPE_ATTRS), $.type_attribute),
      $.align_attribute,
      $.unsafe_portable,
    ))),

    align_attribute: $ => seq('align', '(', $.integer_literal, ')'),

    unsafe_portable: $ => seq(
      'unsafe',
      'portable',
      optional(seq('(', commaSep(alias($.identifier, $.type_identifier)), ')')),
    ),

    invariant_clause: $ => seq('invariant', sep1($.fact, choice(',', '&&'))),

    field_declaration_list: $ => seq('{', commaSep($.field_declaration), '}'),

    // `= e`: the field's default, a `const` a literal not giving the field takes (surface.md §3).
    field_declaration: $ => seq(
      optional($.visibility_modifier),
      field('name', alias($.identifier, $.field_identifier)),
      ':',
      field('type', $._type),
      optional(seq('=', field('default', $._expression))),
    ),

    drop_glue: $ => seq('drop', optional($.within_clause), optional($.row), field('body', $.block)),

    enum_item: $ => seq(
      repeat($.attribute_item),
      optional($.visibility_modifier),
      optional($._exported),
      'enum',
      field('name', alias($.identifier, $.type_identifier)),
      optional(field('type_parameters', $.type_parameters)),
      optional($.type_attributes),
      field('body', $.enum_variant_list),
    ),

    enum_variant_list: $ => seq('{', commaSep($.enum_variant), '}'),

    // `from V(X)`: a conversion variant, which `?` wraps an `X` error by; `from` alone is a name.
    // `V { f: A }` names its fields.
    enum_variant: $ => seq(
      optional(field('conversion', 'from')),
      field('name', choice($.identifier, alias('from', $.identifier))),
      optional(choice(
        seq('(', commaSep($._type), ')'),
        field('body', $.field_declaration_list),
      )),
    ),

    function_item: $ => seq(
      repeat($.attribute_item),
      optional($.visibility_modifier),
      // `const fn`: another package's `const` may call it (core.md R-Comptime clause 8).
      optional('const'),
      // Its calls are written inside `unsafe` (core.md R-UnsafeScope clause 12).
      optional('unsafe'),
      $._function_head,
      field('body', $.block),
    ),

    // `#[builtin] pub fn …;`: a built-in function's or method's declaration in std, bodiless
    // (surface.md §3 "Built-in declarations").
    builtin_function_item: $ => seq(
      repeat1($.attribute_item),
      $.visibility_modifier,
      $._function_head,
      ';',
    ),

    // A required trait method (surface.md §3 `titem`).
    function_signature_item: $ => seq(
      repeat($.attribute_item),
      $._function_head,
      ';',
    ),

    _function_head: $ => seq(
      'fn',
      field('name', $.identifier),
      optional(field('type_parameters', $.type_parameters)),
      field('parameters', $.parameters),
      optional(seq('->', field('return_type', $._type))),
      optional('terminates'),
      optional($.within_clause),
      optional($.row),
      optional($.requires_clause),
      optional($.ensures_clause),
      optional($.where_clause),
    ),

    parameters: $ => seq(
      '(',
      optional(choice(
        seq($.self_parameter, optional(seq(',', commaSep($.parameter)))),
        sepTrailing1($.parameter, ','),
      )),
      ')',
    ),

    self_parameter: $ => seq(optional(seq('&', optional($.mutable_specifier))), $.self),

    mutable_specifier: _ => 'mut',

    // `name: &out T` (R-Init).
    parameter: $ => seq(
      field('pattern', $._pattern_alt),
      ':',
      choice(
        field('type', $._type),
        seq($.out_reference, field('type', $._type)),
      ),
    ),

    requires_clause: $ => seq('requires', sep1($.fact, choice(',', '&&'))),

    // `ensures result <= n`: facts of the result (R-EnsureFact), `result` a plain identifier;
    // `Some((i, j)) => i < j && j < n`: facts of the payload of a result of variant `Some`;
    // `Found { at } => at < n`, of one whose field is named.
    ensures_clause: $ => seq('ensures', sepTrailing1($.fact_chain, ',')),

    fact_chain: $ => seq(optional($.fact_guard), sep1($.fact, '&&')),

    fact_guard: $ => seq(
      choice(
        seq(
          field('variant', choice($.identifier, $.scoped_identifier)),
          '(',
          commaSep($._pattern),
          ')',
        ),
        $.struct_pattern,
      ),
      '=>',
    ),

    // `a.len() <= N * 2 + 1`: a comparison of two terms at `+`'s precedence (surface.md §3
    // "Fact terms").
    fact: $ => choice(
      prec.left(PREC.compare, seq(
        field('left', $._expression),
        field('operator', choice('<', '<=', '>', '>=', '==', '!=')),
        field('right', $._expression),
      )),
      $.membership_expression,
      $.pattern_test_expression,
    ),

    // An origin range's bound: `path ± int` or an integer.
    origin_term: $ => choice(
      seq(optional('-'), $.integer_literal),
      seq(
        sep1($.identifier, '.'),
        optional(seq('(', ')')),
        optional(seq(choice('+', '-'), $.integer_literal)),
      ),
    ),

    where_clause: $ => seq('where', sepTrailing1($.where_predicate, ',')),

    where_predicate: $ => seq(
      field('left', alias($.identifier, $.type_identifier)),
      optional(seq('::', field('name', alias($.identifier, $.type_identifier)))),
      ':',
      field('bounds', $.bounds),
    ),

    extern_item: $ => seq(
      repeat($.attribute_item),
      optional($.visibility_modifier),
      'extern',
      field('abi', $.string_literal),
      'fn',
      field('name', $.identifier),
      '(',
      commaSep($.parameter),
      ')',
      optional(seq('->', field('return_type', $._type))),
      // weir's parser refuses it with the extern's S-Name sentence, so its cases are not
      // `S-Parse` ones `just tree-sitter` skips: parsed here.
      optional($.within_clause),
      optional(seq('with', $.effect_list)),
      choice(
        // `;` for no model: an authority extern, whose model is a `model` handler (W-Link).
        seq($.extern_link, choice(field('body', $.block), ';')),
        field('body', $.block),
      ),
    ),

    // `static NAME: T;`, storage of the process or each thread; `extern static`, C's (W-Static).
    static_item: $ => seq(
      repeat($.attribute_item),
      optional($.visibility_modifier),
      optional('extern'),
      'static',
      field('name', $.identifier),
      ':',
      field('type', $._type),
      optional($.extern_link),
      ';',
    ),

    // `link "sym"`: the C symbol the extern binds; with no row before it, its row is `{}` (W-Link).
    extern_link: $ => seq('link', choice(
      field('symbol', $.string_literal),
      // `link *p`: the C function at the address `p`, the first parameter, is.
      seq('*', field('pointer', $.identifier)),
    )),

    // Before a `fn` C calls (W-Export), or a type C has by a handle (R-ExportHandle).
    _exported: $ => seq('export', field('abi', $.string_literal)),

    // `export "C" fn f(…) { … }`: a function C calls by name (W-Export).
    export_item: $ => seq(
      repeat($.attribute_item),
      optional($.visibility_modifier),
      $._exported,
      $._function_head,
      optional($.extern_link),
      field('body', $.block),
    ),

    handler_item: $ => seq(
      repeat($.attribute_item),
      optional($.visibility_modifier),
      'handler',
      field('name', alias($.identifier, $.type_identifier)),
      optional(field('type_parameters', $.type_parameters)),
      optional($.handler_fields),
      optional(seq(':', repeat1(alias(choice(...HANDLER_ATTRS), $.handler_attribute)))),
      'for',
      field('effect', $._path),
      optional(field('type_arguments', $.type_arguments)),
      optional(seq('in', field('serves', $.identifier))),
      optional(seq('->', field('answer_type', $._type))),
      optional($.within_clause),
      optional($.row),
      choice(field('body', $.handler_body), ';'),
    ),

    handler_fields: $ => seq('(', commaSep($.handler_field), ')'),

    handler_field: $ => seq(
      optional($.mutable_specifier),
      field('name', alias($.identifier, $.field_identifier)),
      ':',
      field('type', $._type),
    ),

    handler_body: $ => seq(
      '{',
      repeat($.clause),
      optional($.finally_clause),
      optional($.forward_clause),
      '}',
    ),

    // `..Fs`: the operations with no clause go to the capability named.
    forward_clause: $ => seq('..', field('capability', $._path)),

    // `[kind] fn op(x, y: T) [cont k] { … }`, or the generic clause `fn _<A, R>(op: Op, args: A) -> R`.
    clause: $ => seq(
      repeat($.attribute_item),
      optional(field('kind', $.control_kind)),
      'fn',
      field('name', $.identifier),
      optional(field('type_parameters', $.type_parameters)),
      '(',
      commaSep($.clause_parameter),
      ')',
      optional(seq('->', field('return_type', $._type))),
      optional(seq('cont', field('continuation', $.identifier))),
      field('body', $.block),
    ),

    clause_parameter: $ => seq(
      field('pattern', $.identifier),
      optional(seq(':', field('type', $._type))),
    ),

    finally_clause: $ => seq(
      repeat($.attribute_item),
      'finally',
      optional(seq('[', $.identifier, ']')),
      field('body', $.block),
    ),

    trait_item: $ => seq(
      repeat($.attribute_item),
      optional($.visibility_modifier),
      'trait',
      field('name', alias($.identifier, $.type_identifier)),
      optional(field('type_parameters', $.type_parameters)),
      field('body', $.trait_body),
    ),

    trait_body: $ => seq('{', repeat(choice(
      $.associated_type,
      $.associated_row,
      $.const_item,
      $.function_signature_item,
      $.function_item,
    )), '}'),

    associated_type: $ => seq(
      repeat($.attribute_item),
      'type',
      field('name', alias($.identifier, $.type_identifier)),
      optional(seq('=', field('type', $._type))),
      ';',
    ),

    // `row E;`: an associated row, which an implementing type fixes (design decision 74).
    associated_row: $ => seq(
      repeat($.attribute_item),
      'row',
      field('name', alias($.identifier, $.type_identifier)),
      ';',
    ),

    // `impl [<…>] [Name<…>] [Trait<…> for] T { … }` or `… for T = H;` (surface.md §3 `impl`).
    impl_item: $ => seq(
      repeat($.attribute_item),
      optional($.visibility_modifier),
      'impl',
      optional(field('type_parameters', $.type_parameters)),
      optional($.impl_name),
      optional(seq(field('trait', $._type), 'for')),
      field('type', $._type),
      choice(
        field('body', $.impl_body),
        seq('=', field('canonical', $._path), ';'),
      ),
    ),

    impl_name: $ => seq(
      field('name', alias($.identifier, $.type_identifier)),
      optional(field('type_parameters', $.type_parameters)),
    ),

    impl_body: $ => seq('{', repeat(choice(
      $.associated_type,
      $.const_item,
      $.function_item,
      $.builtin_function_item,
    )), '}'),

    // ---------------------------------------------------------------- generics and rows

    type_parameters: $ => seq('<', commaSep($.type_parameter), '>'),

    // `r` (a region), `T [: bounds] [= default]`, or a handler's `E: effect`.
    type_parameter: $ => seq(
      field('name', $.identifier),
      optional(seq(':', choice(alias('effect', $.effect_bound), field('bounds', $.bounds)))),
      optional(seq('=', field('default', $._type))),
    ),

    bounds: $ => sep1($._bound, '+'),

    _bound: $ => choice(
      alias(choice(...DESTRUCTION, 'copy', 'portable', 'fix', 'owned'), $.bound_attribute),
      $.drops_bound,
      $.reflect_bound,
      $.function_bound,
      $.trait_bound,
    ),

    drops_bound: $ => seq('drops', $.effect_list),

    reflect_bound: $ => seq(
      'reflect',
      optional('struct'),
      optional(seq('(', commaSep($._path), ')')),
    ),

    // `Fn(A, B) -> R`: a closure bound.
    function_bound: $ => seq(
      'Fn',
      '(',
      commaSep($._type),
      ')',
      optional(seq('->', field('return_type', $._type))),
    ),

    trait_bound: $ => seq(
      field('trait', $._type_path),
      optional(field('arguments', $.bound_type_arguments)),
    ),

    bound_type_arguments: $ => seq('<', commaSep(choice($._type, $.associated_binding)), '>'),

    associated_binding: $ => seq(
      field('name', alias($.identifier, $.type_identifier)),
      '=',
      field('type', $._type),
    ),

    // `with A, t: Throw<E>, Alloc in r any, reserve Net`: a function's capabilities (surface.md §3 `row`).
    row: $ => prec.right(seq('with', sepTrailing1($.row_atom, ','))),

    // A `fn` type's or `dyn Fn`'s row (parse.rs `type_row`): no trailing comma, so a list holding
    // the type takes it; where both readings parse, an atom after a comma wins (`(fn() with A, B)`)
    // unless it is named, which starts the next parameter or field (`f: fn() with A, b: T`).
    type_row: $ => seq(
      'with',
      $.row_atom,
      repeat(prec.dynamic(1, seq(',', $.row_atom))),
    ),

    // `reserve E`: a capability a `pub fn` keeps before it uses it (R-UnusedCap). A name loses to
    // any other reading (`type_row`).
    row_atom: $ => seq(
      optional('reserve'),
      optional(prec.dynamic(-2, seq(field('name', $.identifier), ':'))),
      field('effect', $._path),
      optional(field('type_arguments', $.type_arguments)),
      optional(seq('in', field('region', $.identifier))),
      optional($.op_kinds),
      repeat($._bound_word),
    ),

    op_kinds: $ => seq('{', sepTrailing1($.op_kind, ','), '}'),

    op_kind: $ => seq(field('op', $.identifier), ':', field('kind', $.control_kind)),

    _bound_word: $ => choice(
      alias(choice(...BOUND_WORDS), $.bound_attribute),
      $.row_bound,
      $.inside_bound,
    ),

    // `row {Log, halt, names except {Stdout} ground {halt}}`: names, and wildcards in bound words.
    row_bound: $ => seq('row', '{', commaSep(choice($.identifier, $.row_wildcard)), '}'),

    row_wildcard: $ => seq($.bound_names, optional($.bound_ground)),

    inside_bound: $ => seq('inside', '(', commaSep(choice($.identifier, $.self)), ')'),

    // ---------------------------------------------------------------- types

    _type: $ => choice(
      $.never_type,
      $.unit_type,
      $.parenthesized_type,
      $.tuple_type,
      $.reference_type,
      $.array_type,
      $.function_type,
      $.dyn_type,
      $.generic_type,
      $.homed_type,
      $._type_path,
    ),

    _type_path: $ => choice(alias($.identifier, $.type_identifier), $.scoped_type_identifier),

    scoped_type_identifier: $ => seq(
      field('path', choice($._path, alias($._path_word, $.identifier))),
      '::',
      field('name', alias($.identifier, $.type_identifier)),
    ),

    generic_type: $ => seq(
      field('type', $._type_path),
      field('type_arguments', $.type_arguments),
    ),

    // `Box<T> in r`: `in` names the region of the constructor right before it.
    homed_type: $ => seq(
      field('type', choice($._type_path, $.generic_type)),
      'in',
      field('region', $.identifier),
    ),

    // A lane count (`Simd<f32, 4>`) or a continuation's kind (`Cont<T, once>`) is an argument too.
    type_arguments: $ => seq('<', commaSep(choice($._type, $.integer_literal, $.control_kind)), '>'),

    never_type: _ => '!',

    unit_type: _ => seq('(', ')'),

    parenthesized_type: $ => seq('(', $._type, ')'),

    tuple_type: $ => seq('(', $._type, ',', commaSep($._type), ')'),

    reference_type: $ => referenceType($, $._type),

    // `&{self, x.buf[lo..hi]} T`: the places a result borrows from.
    origin_list: $ => seq('{', commaSep($.origin_path), '}'),

    origin_path: $ => seq(
      sep1(choice($.identifier, $.self), '.'),
      optional(seq('[', $.origin_term, optional(seq('..', $.origin_term)), ']')),
    ),

    // `[T; N]`, `[u8; m::N]`, `[u8]`, `[T; (PAGE - 16) / 16]` (a constant written in place).
    array_type: $ => seq(
      '[',
      field('element', $._type),
      optional(seq(';', field('length', choice(
        prec(1, $.integer_literal), prec(1, $._path), $._expression,
      )))),
      ']',
    ),

    function_type: $ => functionType($, $._type, true),

    for_regions: $ => seq('for', '<', commaSep($.identifier), '>'),

    dyn_type: $ => dynType($, $._type),

    // A closure literal's return type: its trailing `fn` types take no `within`, so `within L {`
    // after it is the body, as with any other return type (parse/expr.rs, the closure literal); a
    // limit on the returned type is written in parentheses, `-> (fn() -> T within L) { … }`.
    _closure_return_type: $ => choice(
      $.never_type,
      $.unit_type,
      $.parenthesized_type,
      $.tuple_type,
      alias($._closure_reference_type, $.reference_type),
      $.array_type,
      alias($._closure_function_type, $.function_type),
      alias($._closure_dyn_type, $.dyn_type),
      $.generic_type,
      $.homed_type,
      $._type_path,
    ),

    _closure_reference_type: $ => referenceType($, $._closure_return_type),

    _closure_function_type: $ => functionType($, $._closure_return_type, false),

    _closure_dyn_type: $ => dynType($, $._closure_return_type),

    // ---------------------------------------------------------------- paths

    _path: $ => choice($.identifier, $.scoped_identifier),

    scoped_identifier: $ => seq(
      field('path', choice($._path, alias($._path_word, $.identifier), $.generic_function)),
      '::',
      field('name', $.identifier),
    ),

    // `resume::held(3)`: a word that starts an expression names a module before `::`.
    _path_word: _ => choice('new', 'destroy', 'forget', 'discard', 'cancel', 'resume', 'par', 'comptime'),

    // `f::<T>`, `Simd::<f32, 4>`: a path with type arguments, before a call or a `::op`.
    generic_function: $ => seq(
      field('function', $._path),
      '::',
      field('type_arguments', $.type_arguments),
    ),

    // ---------------------------------------------------------------- statements

    block: $ => seq(
      '{',
      repeat($._statement),
      optional(choice(
        field('value', choice($._expression, $.assignment_expression)),
        // A local `is` after a statement that ends in `}`, where the word is no operator.
        prec(PREC.block_statement, seq(
          $._blocklike_expression,
          field('value', alias('is', $.identifier)),
        )),
      )),
      '}',
    ),

    _statement: $ => choice(
      $.let_declaration,
      $.const_item,
      $.with_declaration,
      $.expression_statement,
    ),

    expression_statement: $ => choice(
      seq(choice($._expression, $.assignment_expression), ';'),
      prec(PREC.block_statement, prec.dynamic(1, $._blocklike_expression)),
    ),

    let_declaration: $ => seq(
      'let',
      field('pattern', $._pattern),
      choice(
        seq(':', field('type', $._type), ';'),
        seq(
          optional(seq(':', field('type', $._type))),
          '=',
          field('value', $._expression),
          optional(seq('else', field('alternative', $.block))),
          ';',
        ),
      ),
    ),

    assignment_expression: $ => seq(
      field('left', $._expression),
      field('operator', choice(
        '=', '+=', '-=', '*=', '/=', '%=', '+%=', '-%=', '*%=', '+|=', '-|=', '*|=',
        '&=', '|=', '^=', '<<=', '>>=',
      )),
      field('right', $._expression),
    ),

    // ---------------------------------------------------------------- expressions

    _expression: $ => choice(
      $._literal,
      $.interpolated_string,
      $.hole,
      $.identifier,
      $._contextual_identifier,
      $.scoped_identifier,
      $.self,
      $.unit_expression,
      $.parenthesized_expression,
      $.tuple_expression,
      $.array_expression,
      $.struct_expression,
      $.reflect_expression,
      $.new_expression,
      $.call_expression,
      $.method_call_expression,
      $.field_expression,
      $.reflect_field_expression,
      $.index_expression,
      $.try_expression,
      $.unary_expression,
      $.reference_expression,
      $.binary_expression,
      $.membership_expression,
      $.pattern_test_expression,
      $.range_expression,
      $.on_abort_expression,
      $.closure_expression,
      $.dyn_expression,
      $.return_expression,
      $.break_expression,
      $.continue_expression,
      $.destroy_expression,
      $.forget_expression,
      $.discard_expression,
      $.cancel_expression,
      $.resume_expression,
      $._blocklike_expression,
    ),

    // What may start a statement and end it without `;` (parse.rs `is_blocklike_kind`).
    _blocklike_expression: $ => choice(
      $.block,
      $.if_expression,
      $.match_expression,
      $.loop_expression,
      $.while_expression,
      $.for_expression,
      $.comptime_for_expression,
      $.comptime_match_expression,
      $.with_expression,
      $.shield_expression,
      $.within_expression,
      $.unsafe_expression,
      $.wrapping_expression,
      $.par_expression,
    ),

    // A word that starts an expression only before what parse.rs looks for after it (`par[`,
    // `move(`, `dyn |`, `comptime for`, `within` and a name) names a local anywhere else.
    _contextual_identifier: $ => prec(-3, alias(choice('par', 'move', 'dyn', 'comptime', 'within'), $.identifier)),

    // Those of them a call may name: `move(` is a closure's capture list (parse.rs
    // `primary_expr`), the others call the local (`par(2)`).
    _contextual_callee: $ => prec(-3, alias(choice('par', 'dyn', 'comptime', 'within'), $.identifier)),

    unit_expression: _ => seq('(', ')'),

    parenthesized_expression: $ => seq('(', $._expression, ')'),

    tuple_expression: $ => seq('(', $._expression, ',', commaSep($._expression), ')'),

    // `[a, b]` or `[x; n]`.
    array_expression: $ => seq(
      '[',
      optional(choice(
        seq($._expression, ';', field('length', $._expression)),
        sepTrailing1($._expression, ','),
      )),
      ']',
    ),

    struct_expression: $ => seq(
      field('name', $._struct_name),
      field('body', $.field_initializer_list),
    ),

    _struct_name: $ => choice(
      alias($.identifier, $.type_identifier),
      alias($.scoped_identifier, $.scoped_type_identifier),
      alias($.generic_function, $.generic_type),
    ),

    field_initializer_list: $ => seq(
      '{',
      repeat(seq($.field_initializer, ',')),
      optional(choice($.field_initializer, $.base_field_initializer)),
      '}',
    ),

    // `..base`, last: the struct whose value gives every field not named.
    base_field_initializer: $ => seq('..', $._expression),

    // `f: e`, or `f` alone for `f: f`.
    field_initializer: $ => seq(
      field('field', alias($.identifier, $.field_identifier)),
      optional(seq(':', field('value', $._expression))),
    ),

    // `T { [f]: e }`, `[v] { [f]: e }`: a reflected literal; `[v] {}`, the variant with no field.
    reflect_expression: $ => choice(
      seq(
        field('name', choice($._struct_name, seq('[', $.identifier, ']'))),
        '{',
        '[',
        field('field', $.identifier),
        ']',
        ':',
        field('value', $._expression),
        optional(','),
        '}',
      ),
      seq(field('name', seq('[', $.identifier, ']')), '{', '}'),
    ),

    new_expression: $ => prec.right(seq(
      'new',
      optional(seq('[', $.cap_argument, ']')),
      field('name', $._struct_name),
      optional(choice($.arguments, $.field_initializer_list)),
    )),

    call_expression: $ => seq(
      field('function', choice(
        $.identifier,
        $._contextual_callee,
        $.scoped_identifier,
        $.generic_function,
        $.parenthesized_expression,
      )),
      optional(field('capabilities', $.cap_arguments)),
      field('arguments', $.arguments),
    ),

    arguments: $ => seq('(', commaSep(choice($._expression, $.out_argument)), ')'),

    // `&out x`: passes `x` to an `&out` parameter (R-Init).
    out_argument: $ => seq($.out_reference, $._expression),

    cap_arguments: $ => seq('[', commaSep($.cap_argument), ']'),

    // `c`, or `r.alloc`/`r.free`: what a region supplies.
    cap_argument: $ => seq(
      choice($.identifier, $.self),
      optional(seq('.', choice('alloc', 'free'))),
    ),

    method_call_expression: $ => prec(PREC.postfix, seq(
      field('receiver', $._expression),
      '.',
      field('method', alias($.identifier, $.field_identifier)),
      optional(seq('::', field('type_arguments', $.type_arguments))),
      field('arguments', $.arguments),
    )),

    // `s.f`, `t.0`, `t.0.1` (one float token).
    field_expression: $ => prec(PREC.postfix, seq(
      field('value', $._expression),
      '.',
      field('field', choice(
        alias($.identifier, $.field_identifier),
        $.integer_literal,
        $.float_literal,
      )),
    )),

    reflect_field_expression: $ => prec(PREC.postfix, seq(
      field('value', $._expression),
      '.',
      '[',
      field('field', $.identifier),
      ']',
    )),

    // `b[i]`, `b[lo..hi]`, `b[..]`, `b[lo..]`, `b[..hi]`.
    index_expression: $ => prec(PREC.postfix, seq(
      field('value', $._expression),
      '[',
      field('index', choice(
        $._expression,
        seq(optional($._expression), '..', optional($._expression)),
      )),
      ']',
    )),

    try_expression: $ => prec(PREC.postfix, seq($._expression, '?')),

    unary_expression: $ => prec(PREC.unary, seq(
      field('operator', choice('-', '*', '!')),
      field('operand', $._expression),
    )),

    reference_expression: $ => prec(PREC.unary, seq(
      '&',
      optional($.mutable_specifier),
      field('value', $._expression),
    )),

    binary_expression: $ => {
      /** @type {[number, RuleOrLiteral][]} */
      const table = [
        [PREC.or, '||'],
        [PREC.and, '&&'],
        [PREC.compare, choice('==', '!=', '<', '<=', '>', '>=')],
        [PREC.bitor, '|'],
        [PREC.bitxor, '^'],
        [PREC.bitand, '&'],
        [PREC.shift, choice('<<', '>>')],
        [PREC.additive, choice('+', '-', '+%', '-%', '+|', '-|')],
        [PREC.multiplicative, choice('*', '/', '%', '*%', '*|')],
      ];
      // `a ?? b ?? c` is `a ?? (b ?? c)`; `??` is one token, so `x??` is never two `?`.
      const coalesce = prec.right(PREC.coalesce, seq(
        field('left', $._expression),
        field('operator', '??'),
        field('right', $._expression),
      ));
      return choice(coalesce, ...table.map(([p, op]) => prec.left(p, seq(
        field('left', $._expression),
        field('operator', op),
        field('right', $._expression),
      ))));
    },

    membership_expression: $ => prec.left(PREC.compare, seq(
      field('value', $._expression),
      'in',
      field('start', $._expression),
      field('operator', choice('..', '..=')),
      field('end', $._expression),
    )),

    // `e is p`: a pattern that binds nothing, tested as a `Bool`. In a condition the `{` after it
    // opens the body (parse.rs `bare_pattern`), which GLR decides as it does a struct literal's.
    pattern_test_expression: $ => prec.left(PREC.compare, seq(
      field('value', $._expression),
      'is',
      field('pattern', $._pattern),
    )),

    range_expression: $ => prec.left(PREC.range, seq(
      field('start', $._expression),
      field('operator', choice('..', '..=')),
      field('end', $._expression),
    )),

    // `e on_abort { … }`, `e on_abort g`: a guard run if the task is aborted past `e`.
    on_abort_expression: $ => prec.left(PREC.on_abort, seq(
      field('value', $._expression),
      'on_abort',
      field('guard', choice($.block, $.identifier)),
    )),

    closure_expression: $ => prec(PREC.closure, seq(
      optional(choice($.for_regions, $.move_list)),
      field('parameters', $.closure_parameters),
      optional(seq('->', field('return_type', $._closure_return_type))),
      optional($.row),
      field('body', $._expression),
    )),

    closure_parameters: $ => choice(
      '||',
      seq('|', commaSep($.closure_parameter), '|'),
    ),

    closure_parameter: $ => seq(
      field('pattern', $._pattern_alt),
      optional(seq(':', field('type', $._type))),
    ),

    // `move(a, b on_abort g)`: a `held` argument's moved locals.
    move_list: $ => seq('move', '(', commaSep($.move_entry), ')'),

    move_entry: $ => seq(
      $.identifier,
      optional(seq('on_abort', field('guard', choice($.block, $.identifier)))),
    ),

    dyn_expression: $ => seq('dyn', optional($.mutable_specifier), $.closure_expression),

    // `return is` returns a local `is`: no `return` is an operand of the operator.
    return_expression: $ => prec.right(seq(
      'return',
      optional(choice($._expression, alias('is', $.identifier))),
    )),

    break_expression: $ => prec.right(seq('break', optional($.label), optional($._expression))),

    continue_expression: $ => seq('continue', optional($.label)),

    // `destroy x`, `destroy x.f`: a local, or a path of its fields.
    destroy_expression: $ => prec.right(PREC.postfix + 1, seq(
      'destroy',
      optional($.cap_arguments),
      $.identifier,
      repeat(seq('.', field('field', choice(
        alias($.identifier, $.field_identifier),
        $.integer_literal,
        $.float_literal,
      )))),
    )),

    forget_expression: $ => seq('forget', $.identifier),

    discard_expression: $ => seq('discard', $.identifier),

    cancel_expression: $ => seq('cancel', $.identifier),

    resume_expression: $ => seq('resume', $.identifier, '(', $._expression, ')'),

    if_expression: $ => prec.right(seq(
      'if',
      field('condition', $._condition),
      field('consequence', $.block),
      optional(seq('else', field('alternative', choice($.block, $.if_expression)))),
    )),

    _condition: $ => choice($._expression, $.let_condition, $.let_chain),

    // `let p = s`: `s` ends before `&&` (parse.rs `in_let`).
    let_condition: $ => seq(
      'let',
      field('pattern', $._pattern),
      '=',
      field('value', prec.left(PREC.and, $._expression)),
    ),

    // `if a && let p = s && b`: an `&&` chain with a `let` among its operands.
    let_chain: $ => prec.left(PREC.and, choice(
      seq(choice($.let_chain, $.let_condition), '&&', choice($.let_condition, $._expression)),
      seq($._expression, '&&', $.let_condition),
    )),

    match_expression: $ => seq(
      'match',
      field('value', $._expression),
      field('body', $.match_block),
    ),

    // The comma after an arm is optional where a block ends it.
    match_block: $ => seq(
      '{',
      repeat(choice(
        seq($.match_arm, ','),
        prec.dynamic(1, alias($._block_arm, $.match_arm)),
      )),
      optional($.match_arm),
      '}',
    ),

    _block_arm: $ => prec(PREC.block_statement, seq(
      field('pattern', $._pattern),
      optional(field('guard', $.match_guard)),
      '=>',
      field('value', $._blocklike_expression),
    )),

    match_arm: $ => seq(
      field('pattern', $._pattern),
      optional(field('guard', $.match_guard)),
      '=>',
      field('value', choice($._expression, $.assignment_expression)),
    ),

    match_guard: $ => seq('if', field('condition', $._expression)),

    loop_expression: $ => seq(
      optional(seq($.label, ':')),
      'loop',
      optional($.label),
      field('body', $.block),
    ),

    while_expression: $ => seq(
      optional(seq($.label, ':')),
      'while',
      field('condition', $._condition),
      field('body', $.block),
    ),

    for_expression: $ => {
      const input = seq(field('pattern', $._pattern), 'in', field('value', $._expression));
      return seq(
        optional(seq($.label, ':')),
        'for',
        choice(input, seq(repeat1(seq(input, optional('..'), ',')), input, optional('..'))),
        field('body', $.block),
      );
    },

    // `comptime for f in fields::<T>() { … }`, `comptime for v in x.fields() { … }`.
    comptime_for_expression: $ => seq(
      'comptime',
      'for',
      field('pattern', $.identifier),
      'in',
      field('domain', $.field_domain),
      field('body', $.block),
    ),

    field_domain: $ => seq(
      choice(
        seq(choice('variants', 'fields'), '::', $.type_arguments),
        seq($.identifier, '.', 'fields'),
      ),
      '(',
      ')',
    ),

    comptime_match_expression: $ => seq(
      'comptime',
      'match',
      field('value', $._expression),
      '{',
      $.match_arm,
      optional(','),
      '}',
    ),

    // `with H { … }`, `with h = H::<T>[c](args) { … }`, `with r { … }`.
    with_expression: $ => seq($._with_head, field('body', $.block)),
    with_declaration: $ => seq($._with_head, ';'),
    _with_head: $ => seq(
      'with',
      optional(seq(field('name', $.identifier), '=')),
      field('handler', choice($._path, $.generic_function)),
      optional(field('capabilities', $.cap_arguments)),
      optional(field('arguments', $.arguments)),
    ),

    shield_expression: $ => seq('shield', $.block),

    within_expression: $ => seq('within', $.bound_expression, $.block),

    unsafe_expression: $ => seq('unsafe', $.block),

    wrapping_expression: $ => seq('wrapping', $.block),

    // `par[th] i in 0..n { … }`.
    par_expression: $ => seq(
      'par',
      '[',
      field('thread', $.identifier),
      ']',
      field('index', $.identifier),
      'in',
      $.integer_literal,
      '..',
      field('end', $._expression),
      field('body', $.block),
    ),

    // ---------------------------------------------------------------- patterns

    _pattern: $ => choice(
      $._pattern_alt,
      $.or_pattern,
    ),

    // Above a comparison's precedence, so `e is A | B` tests both and is no `|` of `Bool`s.
    or_pattern: $ => prec.left(PREC.bitor, seq($._pattern, '|', $._pattern)),

    _pattern_alt: $ => choice(
      '_',
      $.identifier,
      $._contextual_identifier,
      $.scoped_identifier,
      $.integer_literal,
      $.byte_literal,
      $.char_literal,
      $.string_literal,
      $.byte_string_literal,
      $.negative_literal,
      $.range_pattern,
      $.at_pattern,
      $.boolean_literal,
      $.tuple_pattern,
      $.array_pattern,
      $.tuple_struct_pattern,
      $.struct_pattern,
      $.reflect_pattern,
      $.reference_pattern,
    ),

    // `&p` (`&&p`, two): a borrow, `p` matching what it points to.
    reference_pattern: $ => seq(choice('&', '&&'), field('pattern', $._pattern_alt)),

    negative_literal: $ => seq('-', $.integer_literal),

    // `0..=9`, `b'a'..=b'z'`, `-128i8..0`, `LOW..=m::HIGH`, `10..`, `..=9`: literals or `const`s,
    // one of them may be left open. An end followed by `..` is a range start (precedence over
    // `P { x: 1 .. }`, the rest marker, which wants a comma first).
    _range_bound: $ => prec(1, choice(
      $.integer_literal, $.negative_literal, $.byte_literal, $.char_literal, $._path,
    )),

    range_pattern: $ => choice(
      seq(field('start', $._range_bound), field('operator', '..='), field('end', $._range_bound)),
      prec.right(seq(
        field('start', $._range_bound),
        field('operator', '..'),
        optional(field('end', $._range_bound)),
      )),
      seq(field('operator', choice('..', '..=')), field('end', $._range_bound)),
    ),

    // `n @ 1..=9`: binds one alternative; `|` binds looser, as in Rust.
    at_pattern: $ => seq(field('name', choice($.identifier, $._contextual_identifier)), '@', field('pattern', $._pattern_alt)),

    tuple_pattern: $ => seq('(', commaSep($._pattern), ')'),

    // `[a, b, c]`: an array's elements, or a slice's with one rest among them (`[a, .., z]`,
    // `[head, tail @ ..]`); `[v]` alone is this whatever `v` is (parse.rs reads it as a variant
    // binder's pattern where `v` is one).
    array_pattern: $ => seq('[', commaSep(choice(
      $._pattern, $.rest_pattern, $.segment_pattern,
    )), ']'),

    segment_pattern: $ => seq(
      optional(seq(field('name', choice($.identifier, $._contextual_identifier)), '@')), '..', '[', field('width', $.integer_literal), ']',
    ),

    // `..` or `name @ ..` among an array pattern's elements: the elements between those before
    // and after it, `name` binding them as a view. A `..` before a literal is a range.
    rest_pattern: $ => choice(
      '..',
      seq(field('name', choice($.identifier, $._contextual_identifier)), '@', '..'),
    ),

    tuple_struct_pattern: $ => seq(
      field('type', $._path),
      '(',
      commaSep($._pattern),
      ')',
    ),

    struct_pattern: $ => seq(
      field('type', choice(alias($.identifier, $.type_identifier), alias($.scoped_identifier, $.scoped_type_identifier))),
      '{',
      choice(
        seq(sepTrailing1($.field_pattern, ','), optional('..')),
        optional('..'),
      ),
      '}',
    ),

    field_pattern: $ => seq(
      field('name', alias($.identifier, $.field_identifier)),
      optional(seq(':', field('pattern', $._pattern))),
    ),

    // `[v](p)`: the variant a variant-loop binder stands for, its place borrowed as `p`.
    reflect_pattern: $ => seq('[', $.identifier, ']', '(', $.identifier, ')'),
  },
});
