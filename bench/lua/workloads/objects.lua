-- Objects with a metatable, closures, and garbage: a tree of short-lived nodes over and over.
local n = tonumber(arg and arg[1]) or 14

local Node = {}
Node.__index = Node

function Node.new(left, right)
  return setmetatable({ left = left, right = right }, Node)
end

function Node:count()
  if not self.left then return 1 end
  return 1 + self.left:count() + self.right:count()
end

local function tree(depth)
  if depth == 0 then return Node.new() end
  return Node.new(tree(depth - 1), tree(depth - 1))
end

local kept = tree(n)
local total = 0
for depth = 4, n, 2 do
  for _ = 1, 1 << (n - depth) do total = total + tree(depth):count() end
end

local function counter()
  local i = 0
  return function() i = i + 1; return i end
end
local next_id = counter()
for _ = 1, 1 << n do next_id() end

print("objects", n, kept:count(), total, next_id())
