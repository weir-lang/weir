local t = {} for i = 1, 300000 do t["key" .. (i % 5000)] = i end print(t.key17)
