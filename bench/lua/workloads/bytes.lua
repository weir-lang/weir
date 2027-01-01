local s = ("abcdefghij"):rep(100) local n = 0 for r = 1, 1000 do for i = 1, #s do n = n + s:byte(i) end end print(n)
