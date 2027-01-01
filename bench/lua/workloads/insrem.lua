local t = {} for r = 1, 20 do for i = 1, 100000 do table.insert(t, i) end for i = 1, 100000 do table.remove(t) end end print(#t)
