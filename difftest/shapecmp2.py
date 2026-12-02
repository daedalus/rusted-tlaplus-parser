import subprocess,sys,json,os
import xml.etree.ElementTree as ET
OURS=os.environ.get('TLA_SHAPE','target/debug/shape')
def run(path,lo,hi):
    res=[]
    for i in range(lo,hi):
        f=f'{path}/G{i}.tla'
        mine=subprocess.run([OURS,f],capture_output=True,text=True).stdout.strip()
        r=subprocess.run(['java','-cp','/home/claude/tla2tools.jar','tla2sany.xml.XMLExporter','-o',f],capture_output=True,text=True,timeout=60)
        out=r.stdout; err=r.stdout+r.stderr
        if 'Parse Error' in err or 'Lexical error' in err or 'Fatal errors while parsing' in err: res.append((i,'REJECT',mine,None)); continue
        j=out.find('<?xml'); theirs=None
        if j>=0 and 'failed for node' not in out:
            try:
                root=ET.fromstring(out[j:])
                for d in root.iter('UserDefinedOpKind'):
                    n=d.find('uniquename'); loc=d.find('location/filename')
                    if n is not None and n.text=='Def' and loc is not None and loc.text==os.path.basename(f)[:-4]:
                        def sh(e):
                            if e.tag in('NumeralNode','StringNode','DecimalNode'): return 'a'
                            if e.tag=='OpApplNode':
                                if e.find('boundSymbols') is not None: raise ValueError
                                ops=e.find('operands'); kids=list(ops) if ops is not None else []
                                return 'a' if not kids else '('+' '.join(sh(k) for k in kids)+')'
                            raise ValueError
                        theirs=sh(list(d.find('body'))[0])
            except Exception: theirs=None
        res.append((i,'ACCEPT',mine,theirs))
    return res
if __name__=='__main__':
    lo,hi=int(sys.argv[2]),int(sys.argv[3]); res=run(sys.argv[1],lo,hi)
    cases=json.load(open(sys.argv[1]+'cases.json')) if os.path.exists(sys.argv[1]+'cases.json') else None
    json.dump(res,open(sys.argv[4],'w'))
    acc=sum(1 for _,v,_,_ in res if v=='ACCEPT'); cmp_=sum(1 for _,v,m,t in res if t is not None)
    ad=[(i,v,m) for i,v,m,t in res if (v=='REJECT')!=(m=='REJECT')]
    sd=[(i,m,t) for i,v,m,t in res if t is not None and m!='REJECT' and m!=t]
    print(f'{lo}-{hi}: {len(res)} cases, SANY accepts {acc}, tree-compared {cmp_}, accept/reject mismatches {len(ad)}, tree differences {len(sd)}')
    for i,v,m in ad: print('ACCDIFF',cases[i] if cases else i,'SANY',v,'ours',m)
    for i,m,t in sd: print('TREEDIFF',cases[i] if cases else i,'ours',m,'sany',t)
