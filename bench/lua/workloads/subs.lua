local s = ("abcdefghij"):rep(100) local n = 0 for r = 1, 1000 do for i = 1, #s do if s:sub(i, i) == "a" then n = n + 1 end end end print(n)
