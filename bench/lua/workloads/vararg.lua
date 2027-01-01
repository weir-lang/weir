local function f(...) local a, b = ... return select("#", ...) + a end local n = 0 for i = 1, 2000000 do n = n + f(i, 2, 3) end print(n)
