local V = {} V.__index = V V.__add = function(a, b) return setmetatable({ x = a.x + b.x }, V) end local a = setmetatable({ x = 1 }, V) for i = 1, 1000000 do a = a + a a.x = 1 end print(a.x)
