import random,json,sys
random.seed(int(sys.argv[1])); N=int(sys.argv[2])
INF=["=>","<=>","\\equiv","~>","/\\","\\/","=","#","/=","<",">","<=",">=","\\leq","\\geq","\\in","\\notin","\\subseteq","\\subset","\\supseteq","\\supset","\\cup","\\cap","\\","..","+","-","*","\\div","%","^","\\o","\\X",":>","<:","@@","-+->"]
PRE=["~","-","UNION","SUBSET","DOMAIN","ENABLED","UNCHANGED","[]","<>","\\lnot"]
POST=["'","^+","^*"]
AT=["x","y","z","S","T","1","2"]
cases=[]
for i in range(N):
    parts=[]
    n=random.randint(1,4)
    def operand():
        r=random.random(); a=random.choice(AT)
        if r<.2: return random.choice(PRE)+" "+a
        if r<.3: return a+random.choice(POST)
        return a
    parts.append(operand())
    for _ in range(n):
        parts.append(random.choice(INF)); parts.append(operand())
    e=" ".join(parts)
    cases.append(e)
    open(f'g/G{i}.tla','w').write(f'---- MODULE G{i} ----\nEXTENDS Integers, Sequences, TLC\nVARIABLES x, y, z\nCONSTANTS S, T\nDef == {e}\n====\n')
json.dump(cases,open('gcases.json','w'))
