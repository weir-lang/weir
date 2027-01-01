local n = 0 for i = 1, 1000000 do local ok, v = pcall(math.abs, -i) n = n + v end for i = 1, 100000 do pcall(error, "x") end print(n)
