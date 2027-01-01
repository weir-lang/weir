# Lua programs drawn from a seed: every operator, metamethod, conversion, pattern and format over the
# values that go wrong, each statement protected and what it did printed. `PRE` is their prelude, which
# shows any value as one text on both interpreters. `python3 generate.py SEED` prints one.
import random
import sys

PRE='''local tostring0=tostring local function tostring(v) local s=tostring0(v) if (type(v)=="table" or type(v)=="function") and s:find("0x") or s:find("builtin") then return type(v) end return s end
local out={}
local steps=0
local function tick() steps=steps+1 if steps>4000 then error("too many steps",0) end end
local function show(v,d)
  local t=math.type(v)
  if t then return tostring(v) end
  t=type(v)
  if t=="string" then return string.format("%q",v) end
  if t=="table" then
    d=d or 0
    if d>2 then return "{..}" end
    local ks={}
    local seen={}
    for k,x in next,v do
      local n=(math.type(k)=="float" and "f" or type(k)=="number" and "i" or type(k)):sub(1,1)..show(k,d+1)
      ks[#ks+1]=n.."="..show(x,d+1)
    end
    table.sort(ks)
    return "{"..table.concat(ks,",").."}"
  end
  if t=="function" then return "fn" end
  return tostring(v)
end
local function P(...)
  local r={}
  for i=1,select("#",...) do r[i]=show((select(i,...))) end
  io.write(table.concat(r," "),"\\n")
end
local function E(m) if type(m)=="string" then return m end return show(m) end
local function border(t) local n=rawlen(t) return (n==0 or rawget(t,n)~=nil) and rawget(t,n+1)==nil end
local OP={}
for _,n in ipairs{"add","sub","mul","div","mod","pow","idiv","band","bor","bxor","shl","shr","concat"} do
  OP["__"..n]=function(a,b) tick() local x=type(a)=="table" and rawget(a,"v") or a local y=type(b)=="table" and rawget(b,"v") or b return n..":"..tostring(x)..":"..tostring(y) end
end
OP.__unm=function(a,b) return {"unm",rawequal(a,b)} end
OP.__bnot=function(a,b) return {"bnot"..tostring(a.v)} end
OP.__len=function(a) return (a.v and #tostring(a.v) or 3) end
OP.__eq=function(a,b) tick() return rawget(a,"v")==rawget(b,"v") end
OP.__lt=function(a,b) tick() local x=type(a)=="table" and rawget(a,"v") or a local y=type(b)=="table" and rawget(b,"v") or b return tostring(x)<tostring(y) end
OP.__le=function(a,b) tick() local x=type(a)=="table" and rawget(a,"v") or a local y=type(b)=="table" and rawget(b,"v") or b return tostring(x)<=tostring(y) and "yes" end
OP.__call=function(self,...) tick() return self.v,select("#",...),... end
OP.__tostring=function(s) tick() return "obj<"..tostring(rawget(s,"v"))..">" end
OP.__index=function(t,k) tick() return tostring(k).."?" end
OP.__newindex=function(t,k,v) tick() rawset(t,k,{v}) end
OP.__name="My"
local function obj(v,...)
  local mt={}
  for _,n in ipairs{...} do mt["__"..n]=OP["__"..n] end
  return setmetatable({v=v},mt)
end
'''
R=random
METAS="add sub mul div mod pow idiv band bor bxor shl shr concat unm bnot len eq lt le call tostring index newindex".split()
NUMS="0 1 2 3 -1 7 10 255 0.5 1.5 -2.5 3.0 -0.0 0.0 1e15 1e100 2^53 math.maxinteger math.mininteger math.huge -math.huge 0/0 9007199254740993 1e-5 123456.789 0x10 0x7fffffffffffffff 0xffffffffffffffff 63 64 -64 65 100 1e14 1e16 0.1 1/3 -7".split()
STRS=['""','"a"','"abc"','"hello world"','"10"','"0x1F"','" 12 "','"1e2"','"-3.5"','"a,b,,c"','"k=v; x=y"','"%d"','"\\0z\\0"','"aXbYc"','"[t(e)s]t"','"nan"','"\\n x\\t"','("ab"):rep(25)','("q"):rep(41)','"9999999999999999999"', '"1"','"xyzzy"','"2"','"\\200\\201"']
PATS=['"a"','"."','"%a+"','"%d*"','"(%w)(%w)"','"^%s*(.-)%s*$"','"[%a_][%w_]*"','"%b()"','"%f[%w]%w+"','"(.)%1"','"[^,]*"','"()"','"$"','"^"','"a-"','"[a-c]+"','"%"','"[a"','"(a"','"a)"','"%1"','"[]]"','"[^]]"','"%g+"','"x*"','"l+"','"(l)(l)"','"%u"','"%A"','"[%a-z]"','"[z-a]"','"[a-]"','"."','"((.)(.))"','"%%"','"%z"','".-b"','"b?c?"','"\\0"','"%x%x"','"%p"','"[%s%d]"', '"(()"', '"%b"','"%bx"','"%f"','"%fa"','"[%"','"[%]"','"a*?"','"^^a"','"a$b"','"%0"','"(a)%2"','"(.-)%1"','"%c"']
class G:
    def __init__(s,seed):
        s.r=random.Random(seed); s.n=0; s.scope=[{}]; s.va=[False]; s.loop=[0]; s.lab=0
        s.noerr=False
    def ch(s,*a): return s.r.choice(a)
    def new(s,kind):
        s.n+=1; v='v%d'%s.n; return v
    def add(s,v,kind): s.scope[-1][v]=kind
    def var(s,*kinds):
        c=[v for sc in s.scope for v,k in sc.items() if (not kinds or k in kinds)]
        return s.r.choice(c) if c else None
    def num(s,d=0):
        r=s.r.random()
        if d>3 or r<.3: return s.r.choice(NUMS)
        if r<.5:
            v=s.var('n'); 
            if v: return v
        if r<.8: return '(%s %s %s)'%(s.num(d+1),s.ch('+','-','*','/','%','//','^','&','|','~','<<','>>','+','-','*'),s.num(d+1))
        if r<.84: return '(- %s)'%s.num(d+1)
        if r<.86: return '#'+s.str(d+1)
        if r<.88: return 'rawlen('+s.str(d+1)+')'
        if r<.93: return 'math.%s(%s)'%(s.ch('floor','ceil','abs','tointeger','sqrt'),s.num(d+1))
        if r<.96: return 'math.%s(%s,%s)'%(s.ch('max','min','fmod','ult'),s.num(d+1),s.num(d+1))
        if r<.98: return 'tonumber(%s)'%s.str(d+1)
        return 'select("#",%s)'%s.args(d+1)
    def small(s): return s.r.choice(['0','1','2','3','-1','-2','4','10','5','1.0','"2"','-100','100'])
    def pat(s): return s.r.choice(PATS)
    def fmt(s):
        f='%'+(s.ch('','','-','0','+',' ') if 1 else '')+s.ch('','','5','12','1')+s.ch('','','.0','.3','.10','.')+s.ch('d','i','x','X','o','f','g','e','G','s','a','E')
        f2=f; return s.ch(f,f,f,f,f,f,f,f,'%q','%c','%x','%5X','%#x','%08x','%.4x','%o','%-8.3x','%a','%.2s','%-7s','%5s','%-5c')
    def str(s,d=0):
        r=s.r.random()
        if d>3 or r<.35: return s.r.choice(STRS)
        if r<.5:
            v=s.var('s')
            if v: return v
        if r<.65: return '(%s .. %s)'%(s.ch(s.str(d+1),s.num(d+1)),s.str(d+1))
        if r<.7: return 'tostring(%s)'%s.ch(s.num(d+1),s.str(d+1),s.o(d+1))
        if r<.75: return '(%s):sub(%s,%s)'%(s.str(d+1),s.small(),s.small())
        if r<.79: return '(%s):%s()'%(s.str(d+1),s.ch('upper','lower','reverse','len'))
        if r<.83: return '(%s):rep(%s%s)'%(s.str(d+1),s.ch('0','1','2','3','-1','4','12'),s.ch('',',"-"',',", "'))
        if r<.90: return 'string.format("%s",%s)'%('|'.join(s.fmt() for _ in range(1)),s.ch(s.num(d+1),s.str(d+1),s.num(d+1)))
        if r<.94: return '((%s):gsub(%s,%s))'%(s.str(d+1),s.pat(),s.repl(d+1))
        if r<.97: return 'table.concat({%s},%s)'%(s.args(d+1),s.ch('""','","','nil'))
        return 'type(%s)'%s.any(d+1)
    def repl(s,d): return s.ch('"<%0>"','"%1"','""','"%%"','"%2"','"%"','{a="1",b=true,l=false,x=2.5}','function(a,b) tick() return a and b and a..b end','function(...) return select("#",...) end','string.upper','function(c) local t={} for i=1,2 do t[i]=c..i end return t[2] end')
    def o(s,d=0):
        v=s.var('o')
        if v and s.r.random()<.6: return v
        ms=s.r.sample(METAS,s.r.choice([1,2,4,8,16])); ms=ms+(['le'] if 'lt' in ms and 'le' not in ms else [])
        return 'obj(%s,%s)'%(s.ch(s.num(d+2),s.str(d+2)),','.join('"%s"'%m for m in ms))
    def tab(s,d=0):
        v=s.var('t')
        if v and s.r.random()<.6 or d>3: return v or '{}'
        fs=[]
        for _ in range(s.r.randrange(5)):
            r=s.r.random()
            if r<.5: fs.append(s.any(d+1))
            elif r<.7: fs.append('%s=%s'%(s.ch('x','y','z','v'),s.any(d+1)))
            else: fs.append('[%s]=%s'%(s.ch('1','2','3','4','1.0','2.5','"x"','true',s.num(d+2),s.str(d+2)),s.any(d+1)))
        if s.r.random()<.15: fs.append(s.multi(d+1))
        return '{%s}'%s.ch(', ','; ').join(fs)
    def multi(s,d):
        if s.va[-1] and s.r.random()<.4: return '...'
        r=s.r.random()
        if r<.3: return 'table.unpack(%s)'%('{%s}'%s.args(d+1))
        if r<.5: return '(%s):byte(1,%s)'%(s.str(d+1),s.ch('3','-1'))
        if r<.7: return '(%s):find(%s)'%(s.str(d+1),s.pat())
        if r<.8: return '(%s):match(%s)'%(s.str(d+1),s.pat())
        if r<.9: return 'pcall(%s,%s)'%(s.fn(d+1),s.args(d+1))
        return '%s(%s)'%(s.fn(d+1),s.args(d+1))
    def cond(s,d=0):
        r=s.r.random()
        if r<.3: return '%s %s %s'%(s.num(d+1),s.ch('<','>','<=','>=','==','~='),s.num(d+1))
        if r<.45: return '%s %s %s'%(s.str(d+1),s.ch('<','>','<=','>=','==','~='),s.str(d+1))
        if r<.55: return '%s %s %s'%(s.o(d+1),s.ch('<','>','<=','>=','==','~='),s.o(d+1))
        if r<.65 and d<3: return '(%s %s %s)'%(s.cond(d+1),s.ch('and','or'),s.cond(d+1))
        if r<.75 and d<3: return 'not (%s)'%s.cond(d+1)
        if r<.85: return '%s == %s'%(s.any(d+1),s.any(d+1))
        return s.ch('true','false','nil',s.any(d+1))
    def any(s,d=0):
        r=s.r.random()
        if d>3: return s.ch('nil','true','false',s.r.choice(NUMS),s.r.choice(STRS))
        if r<.3: return s.num(d+1)
        if r<.5: return s.str(d+1)
        if r<.55: return s.ch('nil','true','false')
        if r<.63: return s.tab(d+1)
        if r<.7: return s.o(d+1)
        if r<.74: return '(%s and %s or %s)'%(s.cond(d+1),s.any(d+1),s.any(d+1))
        if r<.78: return '(%s or %s)'%(s.any(d+1),s.any(d+1))
        if r<.80: return '(%s and %s)'%(s.any(d+1),s.any(d+1))
        if r<.83: return '%s[%s]'%(s.pre(s.tab(d+1)),s.any(d+1))
        if r<.85: return '%s.%s'%(s.pre(s.ch(s.tab(d+1),s.o(d+1))),s.ch('x','y','z','v','w'))
        if r<.88: return '(%s %s %s)'%(s.ch(s.o(d+1),s.any(d+1)),s.ch('+','-','*','/','%','//','^','&','|','~','<<','>>','..'),s.any(d+1))
        if r<.90: return '%s%s'%(s.ch('- ','#','~','not '),s.ch(s.o(d+1),s.any(d+1)))
        if r<.93: return '(%s)'%s.multi(d+1)
        if r<.95: return '%s(%s)'%(s.pre(s.o(d+1)),s.args(d+1))
        v=s.var()
        return v or 'nil'
    def pre(s,e): return e if e.isidentifier() and e not in('nil','true','false') else '(%s)'%e
    def args(s,d=0):
        a=[s.any(d+1) for _ in range(s.r.randrange(4))]
        if s.r.random()<.15 and d<3: a.append(s.multi(d+1))
        return ','.join(a) if a else 'nil'
    def fn(s,d=0):
        v=s.var('f')
        if v and s.r.random()<.7 or d>2: return v or 'tick'
        return '(%s)'%s.func()
    def func(s):
        ps=[s.new('p') for _ in range(s.r.randrange(4))]; va=s.r.random()<.4
        s.scope.append({p:s.ch('n','s','x','x') for p in ps}); s.va.append(va); s.loop.append(0)
        b=s.block(s.r.randrange(1,4),2)
        ret='return %s'%s.ch(s.args(1),s.any(1),s.any(1)+','+s.any(1),'%s(%s)'%(s.fn(3),s.args(2)))
        s.scope.pop(); s.va.pop(); s.loop.pop()
        return 'function(%s) tick() %s %s end'%(','.join(ps+(['...'] if va else [])),b,ret)
    def block(s,n,d):
        s.scope.append({}); b=' '.join(s.stmt(d) for _ in range(n)); s.scope.pop(); return b
    def stmt(s,d=0):
        r=s.r.random()
        if r<.2:
            k=s.ch('n','s','t','o','x','f')
            e={'n':s.num,'s':s.str,'t':s.tab,'o':s.o,'x':s.any,'f':lambda:s.fn()}[k]()
            v=s.new(k); s.add(v,k); return 'local %s = %s\n'%(v,e)
        if r<.24:
            e=s.args(); vs=[s.new('x') for _ in range(s.r.randrange(1,4))]
            for v in vs: s.add(v,'x')
            return 'local %s = %s\n'%(','.join(vs),e)
        if r<.34:
            k=s.ch('n','s','x','t'); v=s.var(k)
            if v:
                return '%s = %s\n'%(v,{'n':s.num,'s':s.str,'x':s.any,'t':s.tab}[k]())
        if r<.38:
            a,b=s.var('x','n'),s.var('x','n')
            if a and b: 
                return '%s, %s = %s, %s\n'%(a,b,b,a) if s.r.random()<.5 else '%s, %s = %s\n'%(a,b,s.args())
        if r<.48:
            t=s.var('t','o')
            if t: 
                k=s.ch('.x','.y','.v','[1]','[2]','[3]','[#%s+1]'%t,'[%s]'%s.any(2))
                return '%s%s = %s\n'%(t,k,s.any(1))
        if r<.52:
            t=s.var('t')
            if t: return s.ch('table.insert(%s,%s)'%(t,s.any(2)),'table.insert(%s,%s,%s)'%(t,s.ch('1','2','#%s+1'%t,'3'),s.any(2)),'P(table.remove(%s%s))'%(t,s.ch('',',1',',2')),'table.sort(%s)'%t,'table.sort(%s,function(a,b) tick() return %s end)'%(t,s.ch('a<b','a>b','tostring(a)<tostring(b)','type(a)<type(b)')),'table.move(%s,1,%s,%s)'%(t,s.ch('2','3','#'+t),s.ch('1','2','3')),'P(next(%s,%s))'%('{%s}'%s.any(2),s.ch('nil','1')),'P(border(%s))'%t)+'\n'
        if d<4:
            if r<.60:
                b=s.block(s.r.randrange(1,4),d+1)
                e=s.ch('','else %s '%s.block(1,d+1),'elseif %s then %s '%(s.cond(),s.block(1,d+1)))
                return 'if %s then\n%s%s end\n'%(s.cond(),b,e)
            if r<.66:
                v=s.new('n'); s.scope.append({v:'n'}); s.loop[-1]+=1; s.lab+=1; l=s.lab
                a,b,c=s.ch('1','0','-1','3','1.0','2.5',s.num(3)),s.ch('3','4','0','2.5','5',s.num(3)),s.ch('','','',',2',',-1',',0.5',',1',','+s.num(3))
                body=s.block(s.r.randrange(1,4),d+1); s.loop[-1]-=1; s.scope.pop()
                g='if %s then goto c%d end\n'%(s.cond(3),l) if s.r.random()<.3 else ''
                g2=' ::c%d:: '%l if g else ''
                return 'for %s=%s,%s%s do tick() %s do %s end %s end\n'%(v,a,b,c,g,body,g2)
            if r<.70:
                k,v=s.new('x'),s.new('x'); 
                it=s.ch('ipairs(%s)'%s.tab(2),'string.gmatch(%s,%s)'%(s.str(2),s.pat()),'pairs({%s})'%s.any(2),'ipairs(%s)'%s.o(2))
                s.scope.append({k:'x',v:'x'}); s.loop[-1]+=1; body=s.block(s.r.randrange(1,3),d+1); s.loop[-1]-=1; s.scope.pop()
                return 'for %s,%s in %s do tick() P(%s,%s) %s end\n'%(k,v,it,k,v,body)
            if r<.74:
                s.loop[-1]+=1; c=s.new('n'); s.scope.append({}); b=s.block(s.r.randrange(1,3),d+1); 
                u=s.cond(1); s.scope.pop(); s.loop[-1]-=1
                return s.ch('do local %s=0 while %s<3 and (%s) do tick() %s=%s+1 %s end end\n','do local %s=0 repeat local q=%s local z=(%s) tick() %s=%s+1 %s until %s>3 or z or q>2 end\n')%((c,c,u,c,c,b) ) if False else ('do local %s=0 while %s<3 and (%s) do tick() %s=%s+1 %s end end\n'%(c,c,u,c,c,b) if s.r.random()<.5 else 'do local %s=0 repeat local q=%s local z=(%s) tick() %s=%s+1 %s until %s>3 or z or q>2 end\n'%(c,c,u,c,c,b,c))
            if r<.80:
                v=s.new('f'); f=s.func(); 
                if s.r.random()<.5:
                    s.add(v,'f'); return 'local %s = %s\n'%(v,f)
                s.add(v,'f'); return 'local function %s%s\n'%(v,f[len('function'):])
            if r<.86:
                h=s.ch('pcall(function() %s end)','pcall(function() %s end)','xpcall(function() %s end,function(m) return "H:"..E(m) end)')
                s.loop.append(0); s.va.append(False); b=s.block(s.r.randrange(1,4),d+1); s.loop.pop(); s.va.pop()
                return 'do local ok,m=%s P(ok,E(m)) end\n'%(h%b)
            if r<.88:
                # closures captured in a loop
                a=s.new('t'); s.add(a,'t'); v=s.new('n')
                return 'local %s={} for %s=1,3 do local w=%s*2 %s[%s]=function(x) w=w+(x or 1) %s return w,%s end end P(%s[1](),%s[2](5),%s[1](),%s[3]())\n'%(a,v,v,a,v,s.ch('',v+'='+v+'+1'),v,a,a,a,a)
        if r<.90 and s.loop[-1]>0: return 'if %s then break end\n'%s.cond(2)
        if r<.92: return 'error(%s%s)\n'%(s.ch(s.any(2),s.str(2)),s.ch('',',0',',1',',2')) if s.r.random()<.4 else 'P(pcall(error,%s))\n'%s.any(3)
        if r<.94:
            f=s.var('f'); 
            if f: return 'P(%s(%s))\n'%(f,s.args())
        if r<.95: return 'P(%s)\n'%s.multi(1)
        if s.r.random()<.8:
            s.va.append(False); e=s.ch(s.any,s.any,s.num,s.str,s.cond)(); s.va.pop()
            return 'do local ok,m=pcall(function() return %s end) P(ok,E(m)) end\n'%e
        return 'P(%s)\n'%s.ch(s.any,s.any,s.num,s.str,s.cond)()
def program(seed,n=6):
    g=G(seed); b=[]
    for i in range(n):
        # top-level blocks, each protected, share variables declared before
        if g.r.random()<.35: b.append('do local ok,m=pcall(function() %s end) P(ok,E(m)) end\n'%g.block(g.r.randrange(2,6),1)); 
        else:
            b.append('do local ok,m=pcall(function()\n%s end) P(ok,E(m)) steps=0 end\n'%' '.join(g.stmt(0) for _ in range(5))); g.scope=[{}]
    return PRE+''.join(b)
if __name__=='__main__':
    print(program(int(sys.argv[1])))
