local s = ("a1b2 "):rep(20000) local n = 0 for r = 1, 5 do for a, b in s:gmatch("(%a)(%d)") do n = n + 1 end end print(n, (s:find("zzz")))
