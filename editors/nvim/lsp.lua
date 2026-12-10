-- Start or attach `weir lsp` on `.w` and `.weir` buffers (`filetype = 'weir'`), showing its inlay
-- hints (a `let`'s type, a closure's inferred row); needs Neovim 0.10. Signature help is `<C-s>`
-- in insert mode from 0.11; on 0.10 map it: `vim.keymap.set('i', '<C-s>', vim.lsp.buf.signature_help)`.
vim.api.nvim_create_autocmd('FileType', {
  pattern = 'weir',
  callback = function(args)
    if vim.fn.executable('weir') == 0 then
      return
    end
    vim.lsp.start({
      name = 'weir',
      cmd = { 'weir', 'lsp' },
      root_dir = vim.fs.root(args.buf, { 'weir.pkg', 'Cargo.toml', '.git' })
        or vim.fn.fnamemodify(vim.api.nvim_buf_get_name(args.buf), ':h'),
      on_attach = function(client, bufnr)
        if vim.lsp.inlay_hint and client.server_capabilities.inlayHintProvider then
          vim.lsp.inlay_hint.enable(true, { bufnr = bufnr })
        end
      end,
    })
  end,
})
