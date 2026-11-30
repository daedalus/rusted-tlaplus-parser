import random,json,sys
random.seed(int(sys.argv[1])); N=int(sys.argv[2]); out=sys.argv[3]
def header(level):
    n=random.choice(range(1,9)); 
    f=random.choice(["<{L}>{n}. ","<{L}>{n}. ","<{L}>{n} ","<{L}>. ","<{L}> ","<{L}>a{n}. ","<{L}>{n}a. "])
    if random.random()<.04: return random.choice(["<*> ","<+> ","<*>1. ","<+>2. "])
    return f.format(L=level,n=n)
def terminal(depth):
    r=random.random()
    facts=["y","y, z","a = b","P(x)"]+(["<1>1","<1>2, y","y, <1>1"] if depth>0 and random.random()<.5 else [])
    opts=["OBVIOUS","OMITTED","BY "+random.choice(facts),"BY "+random.choice(facts)+" DEF z","BY DEF z","BY ONLY "+random.choice(facts),"BY","PROOF OBVIOUS","PROOF BY y","BY y DEF a, b","BY M!a"]
    return random.choice(opts)
KINDS=["y","y /\\ z","SUFFICES y","CASE y","PICK a : y","PICK a \\in S : y","HAVE y","TAKE a","TAKE a \\in S","WITNESS a, b","USE y","USE ONLY y","HIDE y DEF z","DEFINE a == 1","ASSUME a PROVE b","SUFFICES ASSUME a PROVE b","ASSUME NEW c \\in S, a PROVE b","\\A a \\in S : b"]
def steps(level,depth):
    parts=[]
    for _ in range(random.randint(0,3)):
        parts.append(header(level)+random.choice(KINDS))
        r=random.random()
        if r<.25: parts.append(terminal(depth+1))
        elif r<.45 and depth<2:
            parts.append(steps(level+random.choice([1,1,1,2]),depth+1))
    if random.random()<.92:
        parts.append(header(level)+"QED")
        r=random.random()
        if r<.3: parts.append(terminal(depth+1))
        elif r<.4 and depth<2: parts.append(steps(level+1,depth+1))
    if random.random()<.05: parts.append(header(max(1,level-1))+"y")
    return " ".join(parts)
cases=[]
for i in range(N):
    r=random.random()
    if r<.15:
        e=random.choice(["LAMBDA a : a","F(LAMBDA a : a)","LAMBDA a, b : a + b","LAMBDA : x","LAMBDA a \\in S : x","LAMBDA a b : x","LAMBDA a : b : c","LAMBDA","F(LAMBDA a, b : a, 2)","LAMBDA a : LAMBDA b : a","x = LAMBDA a : a","LAMBDA a : a /\\ b","(LAMBDA a : a)","F(1, LAMBDA a : a)"])
        cases.append(('expr',e)); body=f"Def == {e}"
    else:
        top=random.choice(["THEOREM x","LEMMA N == x","THEOREM ASSUME x PROVE y","PROPOSITION x","COROLLARY x"])
        lvl=random.choice([1,1,1,2])
        p=random.random()
        if p<.2: tail=terminal(0)
        elif p<.3: tail=""
        else: tail=("PROOF " if random.random()<.15 else "")+steps(lvl,0)
        e=top+" "+tail
        if random.random()<.15: e+="\nUSE "+random.choice(["x","DEF y","x DEF y","ONLY x",""])
        cases.append(('unit',e)); body=e
    open(f'{out}/M{i}.tla','w').write(f'---- MODULE M{i} ----\nVARIABLES x, y, z\n{body}\n====\n')
json.dump(cases,open(out+'cases.json','w'))
