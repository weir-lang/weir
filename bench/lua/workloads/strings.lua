-- Building strings a piece at a time, by table.concat, by format and by gsub.
local n = tonumber(arg and arg[1]) or 200000

local parts = {}
for i = 1, n do parts[#parts + 1] = "item" .. i end
local joined = table.concat(parts, ",")

local s = ""
for i = 1, n // 20 do s = s .. "x" .. i % 10 end

local lines = {}
for i = 1, n // 4 do
  lines[i] = string.format("%05d %-8s|%6.2f", i, parts[i], i / 7)
end
local text = table.concat(lines, "\n")

local words, letters = 0, 0
for w in joined:gmatch("%a+") do words = words + 1; letters = letters + #w end
local swapped, count = text:gsub("(%d+) (%w+)", "%2=%1")
local upper = joined:upper():sub(-20)

print("strings", n, #joined, #s, #text, words, letters, count, #swapped, upper)
