import re,sys,os
src=open('/home/claude/PrattParser.tla').read()
def table(name):
    blk=re.search(name+r' ==\n(.*?)\n\n',src,re.S).group(1)
    return [m.replace('\\\\','\\') for m in re.findall(r'"((?:[^"\\]|\\.)*)" :>',blk)]
INF=table('InfixTable'); PRE=table('PrefixTable'); POST=table('PostfixTable')
os.system('rm -rf p; mkdir p')
n=0
def w(expr):
    global n
    open(f'p/p{n}.tla','w').write(f'---- MODULE p{n} ----\nDef == {expr}\n====\n'); n+=1
for o in INF: w(f'x {o} y')
for o in PRE: w(f'{o} x')
for o in POST: w(f'x{o}')
print(n)
