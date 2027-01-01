local function mk() local n = 0 return function() n = n + 1 return n end end local f = mk() for i = 1, 5000000 do f() end print(f())
