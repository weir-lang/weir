local keep = {} for i = 1, 200000 do keep[i] = { "item" .. i } end local n = 0 for i = 1, 1000000 do n = n + #("tmp" .. i) end print(n)
