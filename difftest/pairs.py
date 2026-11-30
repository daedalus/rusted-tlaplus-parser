import re,os
src=open('/home/claude/PrattParser.tla').read()
def rows(name):
    blk=re.search(name+r' ==\n(.*?)\n\n',src,re.S).group(1)
    return [(m[0].replace('\\\\','\\'),int(m[1]),int(m[2]),m[3],m[4].replace('\\\\','\\')) for m in re.findall(r'"((?:[^"\\]|\\.)*)" :> \[lo \|-> (\d+), hi \|-> (\d+), assoc \|-> (\w+), canon \|-> "((?:[^"\\]|\\.)*)"\]',blk)]
inf=rows('InfixTable'); pre=rows('PrefixTable')
seen={}; reps=[]
for o,lo,hi,a,c in inf:
    k=(lo,hi,a)
    if k not in seen: seen[k]=o; reps.append(o)
print(len(reps),reps)
os.system('rm -rf q; mkdir q'); n=0
def w(e):
    global n
    open(f'q/q{n}.tla','w').write(f'---- MODULE q{n} ----\nDef == {e}\n====\n'); n+=1
for a in reps:
    for b in reps: w(f'x {a} y {b} z')
for p,*_ in pre:
    for b in reps: w(f'{p} x {b} y')
    for b in reps: w(f'x {b} {p} y')
for b in reps: w(f"x' {b} y"); w(f"x {b} y'")
for p,*_ in pre: w(f"{p} x'")
print(n)
