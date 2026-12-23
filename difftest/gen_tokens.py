"""gen_tokens.py OUT N SEED: random modules with unusual but often valid syntax, for PV.java."""
import random,sys,os
d,n,seed=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]); os.makedirs(d,exist_ok=True); r=random.Random(seed)
OPS=['+','-','-.','*','\\cup','=','/\\','\\/',"'",'^+','~','DOMAIN','ENABLED','[]','\\X','..','<1>1','<1>1','F','x','r']
def args(d): return '('+', '.join(r.choice([lambda:e(d-1),lambda:r.choice(OPS)])() if r.random()<.3 else e(d-1) for _ in range(r.randint(1,2)))+')'
def e(d):
    if d<=0: return r.choice(['1','x','r','(x)','<1>1','F'])
    k=r.randrange(9)
    if k<3:
        s=r.choice(OPS)
        if r.random()<.7: s+=r.choice(['',' '])+args(d)
        for _ in range(r.choice([0,0,1,2])):
            s+=r.choice(['!',' ! '])+r.choice([r.choice(OPS[:16]),'1','<<','>>',':','@','x','\\b1','1.2'])
            if r.random()<.4: s+=args(d)
        return s
    if k<5: return e(d-1)+' '+r.choice(OPS[:11])+' '+e(d-1)
    if k==5: return r.choice(['r','x','(x)'])+'.'+r.choice(['f','THEN','_','IF','SF_','WF_','DOMAIN','STATE','@','1'])
    if k==6: return '['+r.choice(['f','THEN','_','IF','x'])+' '+r.choice(['|->',':'])+' '+e(d-1)+r.choice(['',', '+r.choice(['g','NEW'])+' |-> 1'])+']'
    if k==7: return '[r EXCEPT !.'+r.choice(['f','THEN','_','NEW','1'])+' = '+e(d-1)+']'
    return '('+r.choice(['','lab :: ','lab(x) :: ','lab(+) :: ','+ :: ','<1>1 :: '])+e(d-1)+')'
def step():
    k=r.randrange(6)
    if k==0: return ' '.join(r.choice(['a%d == 1'%i,'f%d[y \\in x] == y'%i,'g%d(y) == y'%i,'I%d == INSTANCE Naturals'%i,'a \\prec b == a','LOCAL c == 1','-. y == y','RECURSIVE h(_)']) for i in range(r.randint(1,3)))
    if k==1: return r.choice(['USE ','HIDE '])+r.choice(['','MODULE Naturals','<1>1','MODULE Naturals, <1>1','x, MODULE T'])+r.choice([' ',' DEF ',' DEFS '])+r.choice(['','F','MODULE Naturals','F, MODULE T','MODULE F, <1>1'])
    if k==2: return 'ASSUME '+', '.join(r.choice(['NEW ','NEW CONSTANT ','CONSTANT ','STATE ','NEW ACTION ','VARIABLE ','NEW VARIABLE ',''])+r.choice(['y','G(_)','_ \\prec _','_+_','-. _','- _','_^+','_ ^#','DOMAIN _'])+r.choice(['','',' \\in x']) for _ in range(r.randint(1,2)))+' PROVE '+e(1)
    return e(2)
for i in range(n):
    m='T%05d'%i
    b='---- MODULE %s ----\nEXTENDS Integers\nVARIABLE x\nr == x\nF(a) == a\n'%m
    if r.random()<.5: b+='A == '+e(3)+'\n'
    else: b+='THEOREM TRUE\n<1>1 TRUE\n<1>2 '+step()+'\n<1>3 QED BY '+e(1)+'\n'
    open(f'{d}/{m}.tla','w').write(b+'====\n')
