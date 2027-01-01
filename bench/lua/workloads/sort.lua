-- table.sort by the default order, by a comparison in Lua, and a quicksort written in Lua.
local n = tonumber(arg and arg[1]) or 200000

local seed = 42
local function random()
  seed = (seed * 1103515245 + 12345) % 2147483648
  return seed
end

local function numbers()
  seed = 42
  local t = {}
  for i = 1, n do t[i] = random() end
  return t
end

local function check(t, le)
  for i = 2, #t do assert(le(t[i - 1], t[i])) end
end

local a = numbers()
table.sort(a)
check(a, function(x, y) return x <= y end)

local b = numbers()
table.sort(b, function(x, y) return x > y end)
check(b, function(x, y) return x >= y end)

local function quicksort(t, low, high)
  while low < high do
    local pivot = t[(low + high) // 2]
    local i, j = low, high
    while i <= j do
      while t[i] < pivot do i = i + 1 end
      while pivot < t[j] do j = j - 1 end
      if i <= j then
        t[i], t[j] = t[j], t[i]
        i, j = i + 1, j - 1
      end
    end
    quicksort(t, low, j)
    low = i
  end
end

local c = numbers()
quicksort(c, 1, n)
check(c, function(x, y) return x <= y end)

local sum = 0
for i = 1, n, n // 10 do sum = (sum * 31 + a[i] + b[n + 1 - i] + c[i]) % 1000000007 end
print("sort", n, sum)
