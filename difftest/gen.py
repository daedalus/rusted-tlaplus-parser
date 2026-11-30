import random, re, sys
random.seed(int(sys.argv[2]) if len(sys.argv)>2 else 1)
N=int(sys.argv[1])
src=open('/home/claude/PrattParser.tla').read()
def table(name):
    blk=re.search(name+r' ==\n(.*?)\n\n',src,re.S).group(1)
    return [m.replace('\\\\','\\') for m in re.findall(r'"((?:[^"\\]|\\.)*)" :>',blk)]
INF=table('InfixTable'); PRE=table('PrefixTable'); POST=table('PostfixTable')
INF=[o for o in INF if o not in ('(\\X)',)]
ATOMS=['x','y','z','S','T','1','2','"s"','TRUE']
def atom(): return random.choice(ATOMS)
def chain(d):
    parts=[]
    if random.random()<.3: parts.append(random.choice(PRE)+' ')
    parts.append(expr(d-1) if random.random()<.3 and d>0 else atom())
    for _ in range(random.randint(1,3)):
        if random.random()<.15: parts.append(random.choice(POST))
        parts.append(' '+random.choice(INF)+' ')
        if random.random()<.15: parts.append(random.choice(PRE)+' ')
        parts.append(expr(d-1) if random.random()<.2 and d>0 else atom())
    return ''.join(parts)
def expr(d):
    r=random.random()
    if d<=0 or r<.35: return chain(max(d,0))
    if r<.45: return '('+expr(d-1)+')'
    if r<.52: return 'IF '+expr(d-1)+' THEN '+expr(d-1)+' ELSE '+expr(d-1)
    if r<.58: return '<<'+expr(d-1)+', '+expr(d-1)+'>>'
    if r<.64: return '{'+expr(d-1)+', '+expr(d-1)+'}'
    if r<.70: return '\\A v \\in S : '+expr(d-1)
    if r<.74: return '\\E v : '+expr(d-1)
    if r<.78: return '{v \\in S : '+expr(d-1)+'}'
    if r<.82: return '[a |-> '+expr(d-1)+', b |-> '+expr(d-1)+']'
    if r<.86: return '[v \\in S |-> '+expr(d-1)+']'
    if r<.90: return '[S -> T]'
    if r<.94: return '['+expr(d-1)+']_<<x, y>>'
    return random.choice(PRE)+' '+atom()
for i in range(N):
    e=expr(random.randint(0,2))
    open(f'c{i}.tla','w').write(f'---- MODULE c{i} ----\nEXTENDS Integers, Sequences, TLC\nVARIABLES x, y, z, S, T, P, Q\nDef == {e}\n====\n')
