local function mk(d) if d == 0 then return {} end return { mk(d - 1), mk(d - 1) } end
local function ck(t) if t[1] then return 1 + ck(t[1]) + ck(t[2]) end return 1 end
local keep = mk(16) local n = 0 for i = 1, 20 do n = n + ck(mk(13)) end print(n, ck(keep))
