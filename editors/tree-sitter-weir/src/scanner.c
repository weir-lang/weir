// External scanner for tree-sitter-weir: string text, which a regex token cannot keep apart
// from comments and whitespace, and nested block comments (src/syntax/lex.rs).

#include "tree_sitter/parser.h"

#include <stdbool.h>

enum TokenType {
    STRING_CONTENT,
    INTERPOLATED_CONTENT,
    BLOCK_COMMENT,
    OUT_REFERENCE,
    ERROR_SENTINEL,
};

void *tree_sitter_weir_external_scanner_create(void) { return NULL; }

void tree_sitter_weir_external_scanner_destroy(void *payload) { (void)payload; }

unsigned tree_sitter_weir_external_scanner_serialize(void *payload, char *buffer) {
    (void)payload;
    (void)buffer;
    return 0;
}

void tree_sitter_weir_external_scanner_deserialize(void *payload, const char *buffer,
                                                   unsigned length) {
    (void)payload;
    (void)buffer;
    (void)length;
}

static void advance(TSLexer *lexer) { lexer->advance(lexer, false); }

// Text of a `"…"` or `b"…"` literal up to its closing quote or an escape. A string literal may
// span lines; a byte string may not, which the compiler, not this grammar, reports.
static bool scan_string_content(TSLexer *lexer) {
    bool any = false;
    while (!lexer->eof(lexer)) {
        int32_t c = lexer->lookahead;
        if (c == '"' || c == '\\') {
            break;
        }
        advance(lexer);
        any = true;
    }
    lexer->result_symbol = STRING_CONTENT;
    return any;
}

// Text of an `f"…"` literal: as a string's, and `{{`, `}}` are text; a lone `{` opens a hole.
static bool scan_interpolated_content(TSLexer *lexer) {
    bool any = false;
    for (;;) {
        lexer->mark_end(lexer);
        if (lexer->eof(lexer)) {
            break;
        }
        int32_t c = lexer->lookahead;
        if (c == '"' || c == '\\' || c == '\n') {
            break;
        }
        if (c == '{' || c == '}') {
            advance(lexer);
            if (lexer->lookahead != c) {
                break;
            }
        }
        advance(lexer);
        any = true;
    }
    lexer->result_symbol = INTERPOLATED_CONTENT;
    return any;
}

static bool is_space(int32_t c) {
    return c == ' ' || c == '\t' || c == '\n' || c == '\r' || c == '\f' || c == '\v';
}

static bool is_word(int32_t c) {
    return (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') || c == '_';
}

// `&out` before a name: an `&out` parameter or argument (R-Init); `&out[..n]` and `&out)` borrow
// a local named `out` (parse.rs `fn_param`, `call_arg`). Whatever it consumed when it fails, the
// lexer restarts from where it began.
static bool scan_out_reference(TSLexer *lexer) {
    if (lexer->lookahead != '&') {
        return false;
    }
    advance(lexer);
    for (const char *k = "out"; *k; k++) {
        if (lexer->lookahead != *k) {
            return false;
        }
        advance(lexer);
    }
    if (is_word(lexer->lookahead)) {
        return false;
    }
    lexer->mark_end(lexer);
    while (is_space(lexer->lookahead)) {
        advance(lexer);
    }
    int32_t c = lexer->lookahead;
    if (!(is_word(c) && !(c >= '0' && c <= '9'))) {
        return false;
    }
    lexer->result_symbol = OUT_REFERENCE;
    return true;
}

// `/* … */`, nesting, so commenting out code that holds one works.
static bool scan_block_comment(TSLexer *lexer) {
    if (lexer->lookahead != '/') {
        return false;
    }
    advance(lexer);
    if (lexer->lookahead != '*') {
        return false;
    }
    advance(lexer);
    unsigned depth = 1;
    while (!lexer->eof(lexer)) {
        int32_t c = lexer->lookahead;
        advance(lexer);
        if (c == '/' && lexer->lookahead == '*') {
            advance(lexer);
            depth++;
        } else if (c == '*' && lexer->lookahead == '/') {
            advance(lexer);
            if (--depth == 0) {
                lexer->mark_end(lexer);
                lexer->result_symbol = BLOCK_COMMENT;
                return true;
            }
        }
    }
    return false;
}

bool tree_sitter_weir_external_scanner_scan(void *payload, TSLexer *lexer,
                                            const bool *valid_symbols) {
    (void)payload;
    // Every symbol is valid only during error recovery: no string is open then.
    bool recovering = valid_symbols[ERROR_SENTINEL];
    if (!recovering && valid_symbols[STRING_CONTENT]) {
        return scan_string_content(lexer);
    }
    if (!recovering && valid_symbols[INTERPOLATED_CONTENT]) {
        return scan_interpolated_content(lexer);
    }
    while (is_space(lexer->lookahead)) {
        lexer->advance(lexer, true);
    }
    if (!recovering && valid_symbols[OUT_REFERENCE] && lexer->lookahead == '&') {
        return scan_out_reference(lexer);
    }
    if (valid_symbols[BLOCK_COMMENT]) {
        return scan_block_comment(lexer);
    }
    return false;
}
