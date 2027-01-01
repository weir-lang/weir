local n = 0 for i = 1, 1000000 do local p = { x = i, y = 2, z = 3 } p.w = 1 n = n + p.x + p.w end print(n)
