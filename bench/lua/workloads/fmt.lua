local n = 0 for i = 1, 300000 do n = n + #string.format("%d %5.2f %s", i, i / 3, "x") end print(n)
