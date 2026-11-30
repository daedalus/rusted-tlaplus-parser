import random, json, sys
random.seed(int(sys.argv[2])); N=int(sys.argv[1]); out=sys.argv[3]
ATOMS=["x","x = 1","y' = y + 1","IF x THEN y ELSE z","x \\in S","\\E v \\in S : v = x","P(x)","x /\\ y","(x \\/ y)","[A]_x","f[1] = 2","x' = [x EXCEPT ![1] = 2]"]
CONT=["+ 1","/\\ y","= 2","\\/ z","y","\\in S",")","THEN y ELSE z"]
def atom(): return random.choice(ATOMS)
def gen(col,depth,inline):
    kind=random.choice(["/\\","\\/"]); n=random.randint(1,3); lines=[]
    for i in range(n):
        b=kind if random.random()>.08 else ("\\/" if kind=="/\\" else "/\\")
        c=col if random.random()>.12 else max(0,col+random.choice([-2,-1,1,2]))
        ind='' if (i==0 and inline) else ' '*c
        r=random.random()
        if r<.55: lines.append(f"{ind}{b} {atom()}")
        elif r<.8 and depth<2:
            ic=c+len(b)+1+(random.choice([0,0,0,1,-1]) if random.random()<.1 else 0)
            inner=gen(max(ic,0),depth+1,True)
            lines.append(f"{ind}{b} {inner[0]}"); lines+=inner[1:]
        elif r<.9 and depth<2:
            lines.append(f"{ind}{b}")
            lines+=gen(max(0,random.randint(c-1,c+4)),depth+1,False)
        else:
            lines.append(f"{ind}{b} {atom()}")
            lines.append(' '*random.randint(0,c+4)+random.choice(CONT))
    return lines
cases=[]
for i in range(N):
    if random.random()<.3:
        c=len("Def == "); body="Def == "+"\n".join(gen(c,0,True))
    else:
        body="Def ==\n"+"\n".join(gen(random.randint(0,4),0,False))
    if random.random()<.25: body+="\nNext == x"
    cases.append(('unit',body))
    open(f'{out}/M{i}.tla','w').write(f'---- MODULE M{i} ----\nVARIABLES x, y, z, S, T, f\nP(a) == a\nA == x\n{body}\n====\n')
json.dump(cases,open(out+'cases.json','w'))
