local t = {} local x = 42 for i = 1, 200000 do x = (x * 1103515245 + 12345) % 2147483648 t[i] = x end table.sort(t) print(t[1], t[#t])
