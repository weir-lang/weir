-- Calls and integer arithmetic.
local n = tonumber(arg and arg[1]) or 32

local function fib(n)
  if n < 2 then return n end
  return fib(n - 1) + fib(n - 2)
end

print("fib", n, fib(n))
