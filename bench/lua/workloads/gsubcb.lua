local s = ("the quick brown fox "):rep(500) local n = 0 for r = 1, 20 do s:gsub("%a+", function(w) n = n + #w end) end print(n)
