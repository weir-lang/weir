-- Floating point: the n-body problem's inner loop.
local steps = tonumber(arg and arg[1]) or 50000

local bodies = {
  { x = 0, y = 0, z = 0, vx = 0, vy = 0, vz = 0, mass = 39.47841760435743 },
  { x = 4.84143144246472090, y = -1.16032004402742839, z = -0.10362204447112311,
    vx = 0.60632639299583202, vy = 2.81198684491626016, vz = -0.02521836165988763,
    mass = 0.03769367487038949 },
  { x = 8.34336671824457987, y = 4.12479856412430479, z = -0.40352341711432138,
    vx = -1.01077434617879236, vy = 1.82566237123041186, vz = 0.00841576137658415,
    mass = 0.01128632613196877 },
}

local function advance(dt)
  local n = #bodies
  for i = 1, n do
    local a = bodies[i]
    for j = i + 1, n do
      local b = bodies[j]
      local dx, dy, dz = a.x - b.x, a.y - b.y, a.z - b.z
      local d2 = dx * dx + dy * dy + dz * dz
      local mag = dt / (d2 * math.sqrt(d2))
      a.vx = a.vx - dx * b.mass * mag
      a.vy = a.vy - dy * b.mass * mag
      a.vz = a.vz - dz * b.mass * mag
      b.vx = b.vx + dx * a.mass * mag
      b.vy = b.vy + dy * a.mass * mag
      b.vz = b.vz + dz * a.mass * mag
    end
  end
  for i = 1, n do
    local b = bodies[i]
    b.x = b.x + dt * b.vx
    b.y = b.y + dt * b.vy
    b.z = b.z + dt * b.vz
  end
end

for _ = 1, steps do advance(0.01) end
print(string.format("floats %d %.9f %.9f %.9f", steps, bodies[2].x, bodies[2].y, bodies[2].z))
