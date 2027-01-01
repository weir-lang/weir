local x = 1 for i = 1, 5000000 do x = ((x << 3) ~ i) & 0xffffff | 1 end print(x)
