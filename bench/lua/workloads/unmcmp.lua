local n = 0 for i = 1, 5000000 do local a = -i if not (a < 0) or a == 3.5 then n = n + 1 end n = n + (i % 3 == 0 and 1 or 0) end print(n)
