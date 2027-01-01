-- N-queens: how many ways to place n queens. Arrays of booleans and recursion.
local n = tonumber(arg and arg[1]) or 9

local columns, up, down = {}, {}, {}
for i = 1, n do columns[i] = false end
for i = 1, 2 * n do up[i], down[i] = false, false end

local solutions = 0

local function place(row)
  if row > n then
    solutions = solutions + 1
    return
  end
  for c = 1, n do
    local u, d = row + c - 1, row - c + n
    if not (columns[c] or up[u] or down[d]) then
      columns[c], up[u], down[d] = true, true, true
      place(row + 1)
      columns[c], up[u], down[d] = false, false, false
    end
  end
end

place(1)
print("queens", n, solutions)
